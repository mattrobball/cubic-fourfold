module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Convex.FullSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.Measure.Haar.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_path_perm_equiv
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.full_simplex_tail_equiv
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_tail_coordinates
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.monotone_shuffle
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.ae_disjoint_simplex_tail_ranges

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- Almost every point of the product of the full simplices lies in the image of exactly
one shuffle path simplex: the path is obtained by merging the negated tail sums of the
two components, and uniqueness holds off the cross-block ties, which are null. -/
@[blueprint "HodgeAtoms.shuffleSimplex_ae_partition"]
theorem shuffleSimplex_ae_partition : ∀ p q : ℕ,
    ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
      ∂MeasureTheory.volume.restrict (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q),
      ∃! x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val},
        y ∈ (fun z : EuclideanSpace ℝ (Fin (p + q)) =>
          (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z)) '' TauCeti.fullSimplex (p + q) := by
  intro p q
  obtain ⟨e, he⟩ := shufflePath_perm_equiv (p := p) (q := q)
  obtain ⟨Tp, hTp_apply, -, hTp_mem⟩ := fullSimplex_tailEquiv p
  obtain ⟨Tq, hTq_apply, -, hTq_mem⟩ := fullSimplex_tailEquiv q
  obtain ⟨Tn, hTn_apply, -, hTn_mem⟩ := fullSimplex_tailEquiv (p + q)
  have hdisj_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
      ∂MeasureTheory.volume.restrict (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q),
      Disjoint (Set.range (fun j : Fin p => ∑ k : Fin p with j ≤ k, y.1 k))
        (Set.range (fun j : Fin q => ∑ k : Fin q with j ≤ k, y.2 k)) :=
    MeasureTheory.ae_restrict_of_ae (ae_disjoint_simplex_tail_ranges p q)
  have hmem_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
      ∂MeasureTheory.volume.restrict (TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q),
      y ∈ TauCeti.fullSimplex p ×ˢ TauCeti.fullSimplex q :=
    MeasureTheory.ae_restrict_mem
      ((TauCeti.isClosed_fullSimplex p).measurableSet.prod
        (TauCeti.isClosed_fullSimplex q).measurableSet)
  filter_upwards [hdisj_ae, hmem_ae] with y hdisj hymem
  obtain ⟨hy1, hy2⟩ := hymem
  -- Negated tail sums of the two components.
  let a : Fin p → ℝ := fun j => -∑ k : Fin p with j ≤ k, y.1 k
  let b : Fin q → ℝ := fun j => -∑ k : Fin q with j ≤ k, y.2 k
  have ha_apply : ∀ j, a j = -∑ k : Fin p with j ≤ k, y.1 k := fun j => rfl
  have hb_apply : ∀ j, b j = -∑ k : Fin q with j ≤ k, y.2 k := fun j => rfl
  have hanti_p : Antitone (Tp y.1 : Fin p → ℝ) := ((hTp_mem y.1).mp hy1).1
  have hanti_q : Antitone (Tq y.2 : Fin q → ℝ) := ((hTq_mem y.2).mp hy2).1
  have ha_mono : Monotone a := by
    intro i j hij
    rw [ha_apply i, ha_apply j, ← hTp_apply y.1 i, ← hTp_apply y.1 j]
    exact neg_le_neg (hanti_p hij)
  have hb_mono : Monotone b := by
    intro i j hij
    rw [hb_apply i, hb_apply j, ← hTq_apply y.2 i, ← hTq_apply y.2 j]
    exact neg_le_neg (hanti_q hij)
  obtain ⟨σ0, hσmono, hσstrict1, hσstrict2, hσuniq⟩ :=
    exists_monotone_shuffle ha_mono hb_mono
  let σ0sub : {σ : Equiv.Perm (Fin (p + q)) //
      StrictMono (σ.symm ∘ Fin.castAdd q) ∧ StrictMono (σ.symm ∘ Fin.natAdd p)} :=
    ⟨σ0, hσstrict1, hσstrict2⟩
  let x0 : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
      ∀ i, (y.1 i).val + (y.2 i).val = i.val} := e.symm σ0sub
  have he_x0 : e x0 = σ0sub := Equiv.apply_symm_apply e σ0sub
  have he0_val : (e x0).val = σ0 := congrArg Subtype.val he_x0
  -- Tail sums of a path image are tail sums of the source at the inverse positions.
  have key1 : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val})
      (z : EuclideanSpace ℝ (Fin (p + q))) (j : Fin p),
      (∑ k : Fin p with j ≤ k, TauCeti.simplexMapAmbient x.val.1 z k) =
        Tn z ((e x).val.symm (Fin.castAdd q j)) := by
    intro x z j
    rw [hTn_apply z ((e x).val.symm (Fin.castAdd q j))]
    exact shuffleSimplex_tailCoordinates x.val.1
      (fun j => (e x).val.symm (Fin.castAdd q j)) (fun i j => (he x i).1 j) z j
  have key2 : ∀ (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val})
      (z : EuclideanSpace ℝ (Fin (p + q))) (j : Fin q),
      (∑ k : Fin q with j ≤ k, TauCeti.simplexMapAmbient x.val.2 z k) =
        Tn z ((e x).val.symm (Fin.natAdd p j)) := by
    intro x z j
    rw [hTn_apply z ((e x).val.symm (Fin.natAdd p j))]
    exact shuffleSimplex_tailCoordinates x.val.2
      (fun j => (e x).val.symm (Fin.natAdd p j)) (fun i j => (he x i).2 j) z j
  -- Every index of `Fin (p + q)` is in one of the two blocks.
  have hcases : ∀ t : Fin (p + q),
      (∃ j : Fin p, t = Fin.castAdd q j) ∨ ∃ k : Fin q, t = Fin.natAdd p k := by
    intro t
    by_cases ht : t.val < p
    · exact Or.inl ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨t.val - p, by have := t.isLt; omega⟩, ?_⟩
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
  -- The merged negated tails define the source point.
  let wfun : Fin (p + q) → ℝ := fun t => -(Fin.append a b (σ0 t))
  let w : EuclideanSpace ℝ (Fin (p + q)) := WithLp.toLp 2 wfun
  have hw_apply : ∀ t, w t = wfun t := fun t => rfl
  have hw_anti : Antitone (w : Fin (p + q) → ℝ) := by
    intro i j hij
    show w j ≤ w i
    rw [hw_apply j, hw_apply i]
    exact neg_le_neg (hσmono hij)
  have hw_mem : ∀ t, w t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rcases hcases (σ0 t) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hwt : w t = Tp y.1 j := by
        rw [hw_apply]
        show -(Fin.append a b (σ0 t)) = Tp y.1 j
        rw [hj, Fin.append_left, ha_apply, neg_neg, hTp_apply y.1 j]
      rw [hwt]
      exact ((hTp_mem y.1).mp hy1).2 j
    · have hwt : w t = Tq y.2 j := by
        rw [hw_apply]
        show -(Fin.append a b (σ0 t)) = Tq y.2 j
        rw [hj, Fin.append_right, hb_apply, neg_neg, hTq_apply y.2 j]
      rw [hwt]
      exact ((hTq_mem y.2).mp hy2).2 j
  let z : EuclideanSpace ℝ (Fin (p + q)) := Tn.symm w
  have hTn_z : Tn z = w := LinearEquiv.apply_symm_apply Tn w
  have hz_mem : z ∈ TauCeti.fullSimplex (p + q) := by
    rw [hTn_mem z]
    refine ⟨?_, ?_⟩
    · rw [hTn_z]
      exact hw_anti
    · intro j
      have hj : Tn z j = w j := by rw [hTn_z]
      rw [hj]
      exact hw_mem j
  -- The source point maps to `y`: compare tail sums in both factors.
  have hmap1 : TauCeti.simplexMapAmbient x0.val.1 z = y.1 := by
    have hT : Tp (TauCeti.simplexMapAmbient x0.val.1 z) = Tp y.1 := by
      ext j
      show Tp (TauCeti.simplexMapAmbient x0.val.1 z) j = Tp y.1 j
      rw [hTp_apply, key1 x0 z j, he0_val, hTn_z, hw_apply]
      show -(Fin.append a b (σ0 (σ0.symm (Fin.castAdd q j)))) = Tp y.1 j
      rw [Equiv.apply_symm_apply, Fin.append_left, ha_apply, neg_neg, hTp_apply]
    have := congrArg Tp.symm hT
    simpa using this
  have hmap2 : TauCeti.simplexMapAmbient x0.val.2 z = y.2 := by
    have hT : Tq (TauCeti.simplexMapAmbient x0.val.2 z) = Tq y.2 := by
      ext j
      show Tq (TauCeti.simplexMapAmbient x0.val.2 z) j = Tq y.2 j
      rw [hTq_apply, key2 x0 z j, he0_val, hTn_z, hw_apply]
      show -(Fin.append a b (σ0 (σ0.symm (Fin.natAdd p j)))) = Tq y.2 j
      rw [Equiv.apply_symm_apply, Fin.append_right, hb_apply, neg_neg, hTq_apply]
    have := congrArg Tq.symm hT
    simpa using this
  have hmem : y ∈ (fun z' : EuclideanSpace ℝ (Fin (p + q)) =>
      (TauCeti.simplexMapAmbient x0.val.1 z',
        TauCeti.simplexMapAmbient x0.val.2 z')) '' TauCeti.fullSimplex (p + q) :=
    ⟨z, hz_mem, Prod.ext hmap1 hmap2⟩
  refine ⟨x0, hmem, ?_⟩
  intro x' hx'
  obtain ⟨z', hz'_mem, hz'_eq⟩ := hx'
  have hz1 : TauCeti.simplexMapAmbient x'.val.1 z' = y.1 := congrArg Prod.fst hz'_eq
  have hz2 : TauCeti.simplexMapAmbient x'.val.2 z' = y.2 := congrArg Prod.snd hz'_eq
  -- The permutation of `x'` also merges the negated tails monotonically.
  have hEqFun : ∀ t, Fin.append a b ((e x').val t) = -(Tn z' t) := by
    intro t
    rcases hcases ((e x').val t) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have ht_eq : (e x').val.symm (Fin.castAdd q j) = t := by
        rw [← hj]
        exact Equiv.symm_apply_apply _ _
      rw [hj, Fin.append_left, ha_apply, ← hz1, key1 x' z' j,
        ht_eq]
    · have ht_eq : (e x').val.symm (Fin.natAdd p j) = t := by
        rw [← hj]
        exact Equiv.symm_apply_apply _ _
      rw [hj, Fin.append_right, hb_apply, ← hz2, key2 x' z' j,
        ht_eq]
  have hmono' : Monotone (Fin.append a b ∘ (e x').val) := by
    intro i j hij
    show Fin.append a b ((e x').val i) ≤ Fin.append a b ((e x').val j)
    rw [hEqFun i, hEqFun j]
    exact neg_le_neg (((hTn_mem z').mp hz'_mem).1 hij)
  have hdisj_ab : Disjoint (Set.range a) (Set.range b) := by
    rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
    have hab : a j = b k := hk.symm
    rw [ha_apply, hb_apply] at hab
    have htail : (∑ k' : Fin p with j ≤ k', y.1 k') =
        ∑ k' : Fin q with k ≤ k', y.2 k' := neg_inj.mp hab
    exact hdisj ⟨j, rfl⟩ ⟨k, htail.symm⟩
  have hσeq : (e x').val = σ0 :=
    hσuniq hdisj_ab (e x').val hmono' (e x').property.1 (e x').property.2
  have he_eq : e x' = e x0 := by
    apply Subtype.ext
    show (e x').val = (e x0).val
    rw [hσeq, he0_val]
  exact e.injective he_eq

end HodgeAtoms
