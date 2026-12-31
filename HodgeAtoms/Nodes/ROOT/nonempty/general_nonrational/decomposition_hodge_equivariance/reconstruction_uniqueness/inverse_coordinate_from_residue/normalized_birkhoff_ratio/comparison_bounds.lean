module

public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj Classical AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Every coefficient of a formal Laurent series over Laurent polynomials is bounded below in
its integer exponent: its support is well ordered. -/
theorem laurentSeries_coeff_low (a : LaurentSeries (LaurentPolynomial ℂ)) :
    ∃ low : ℤ, ∀ k < low, a.coeff k = 0 := by
  by_cases hs : a.support.Nonempty
  · refine ⟨(HahnSeries.isWF_support a).min hs, fun k hk => ?_⟩
    by_contra hne
    have hmem : k ∈ a.support := (HahnSeries.mem_support a k).mpr hne
    exact (not_lt_of_ge ((HahnSeries.isWF_support a).min_le hs hmem)) hk
  · refine ⟨0, fun k hk => ?_⟩
    have hnot : k ∉ a.support := by
      rw [Set.not_nonempty_iff_eq_empty.mp hs]
      exact Set.notMem_empty k
    by_contra hne
    exact hnot ((HahnSeries.mem_support a k).mpr hne)

/-- The inverse isomorphism of the bundled center data induces the identity on ordinary
cohomology. -/
theorem comparison_center_inv_pullback
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (x : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) :
    ordinaryCohomologyPullback ℂ (Point.continuousMap
      (masterCenterNormalData X I r hr codimension).2.1.inv) x = x := by
  have h := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
  refine Eq.trans ?_ (ordinaryCohomologyPullback_id_apply (X := TopCat.of
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) x)
  exact congrArg (fun f : TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ⟶
    TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) =>
      ordinaryCohomologyPullback ℂ f.hom x) h

/-- The master effective energy extends to a pole weight on the whole coordinate lattice and
bulk monomials: positive on nonzero pairs of the effective curve monoid and a bulk monomial, and
with finite sublevels over the effective curve monoid. -/
theorem exists_master_pole_weight
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    {K : Type} [Fintype K] :
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    ∃ ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) →+ ℝ,
      (∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m)) ∧
      ∀ B : ℝ,
        {p : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) | p.1 ∈ Wdeg ∧ ρ p ≤ B}.Finite := by
  classical
  intro Wdeg
  obtain ⟨E, hEapply, hEnonneg, hEfin, hEexc⟩ :=
    masterEffectiveEnergy_exists_extension X.over I r hr codimension
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  let bulkWeight : (K →₀ ℕ) →+ ℝ :=
    { toFun := fun m => ((Finsupp.degree m : ℕ) : ℝ)
      map_zero' := by simp
      map_add' := fun m n => by
        change ((Finsupp.degree (m + n) : ℕ) : ℝ) =
          ((Finsupp.degree m : ℕ) : ℝ) + ((Finsupp.degree n : ℕ) : ℝ)
        rw [show (Finsupp.degree (m + n) : ℕ) = Finsupp.degree m + Finsupp.degree n from
          map_add (Finsupp.degree : (K →₀ ℕ) →+ ℕ) m n, Nat.cast_add] }
  let ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) →+ ℝ :=
    { toFun := fun p => E p.1 + bulkWeight p.2
      map_zero' := by simp
      map_add' := fun p q => by
        change E (p.1 + q.1) + bulkWeight (p.2 + q.2) =
          (E p.1 + bulkWeight p.2) + (E q.1 + bulkWeight q.2)
        rw [map_add, map_add]
        ring }
  have hEpos_of_ne : ∀ l, l ∈ Wdeg → l ≠ 0 → 0 < E l := by
    intro l hl hl0
    change 0 < E (⟨l, hl⟩ : ↥Wdeg).val
    rw [hEapply ⟨l, hl⟩]
    exact he_pos.1 ⟨l, hl⟩ (by
      intro h
      exact hl0 (by simpa using congrArg Subtype.val h))
  have hρpos : ∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m) := by
    intro l m hl hne
    have hdeg_nn : 0 ≤ bulkWeight m := by
      change (0 : ℝ) ≤ ((Finsupp.degree m : ℕ) : ℝ)
      exact Nat.cast_nonneg _
    have hdeg_pos : m ≠ 0 → 0 < bulkWeight m := by
      intro hm
      have hdpos : 0 < (Finsupp.degree m : ℕ) :=
        Nat.pos_of_ne_zero fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
      change (0 : ℝ) < ((Finsupp.degree m : ℕ) : ℝ)
      exact_mod_cast hdpos
    change 0 < E l + bulkWeight m
    by_cases hl0 : l = 0
    · have hm0 : m ≠ 0 := by
        rcases hne with h | h
        · exact absurd hl0 h
        · exact h
      have hEzero : E l = 0 := by rw [hl0, map_zero]
      have hb := hdeg_pos hm0
      linarith
    · have hEp := hEpos_of_ne l hl hl0
      linarith
  have hsumFin : ∀ N : ℕ, {m : K →₀ ℕ | (Finsupp.degree m : ℕ) ≤ N}.Finite := by
    intro N
    have himg : {m : K →₀ ℕ | (Finsupp.degree m : ℕ) ≤ N} =
        Finsupp.equivFunOnFinite.symm '' {c : K → ℕ | ∑ a, c a ≤ N} := by
      ext m
      constructor
      · intro hm
        refine ⟨Finsupp.equivFunOnFinite m, ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩
        have hsum := Finsupp.equivFunOnFinite_symm_sum (Finsupp.equivFunOnFinite m)
        rw [Finsupp.equivFunOnFinite.symm_apply_apply] at hsum
        have hdegsum : (Finsupp.degree m : ℕ) = m.sum (fun _ n => n) := by
          simp [Finsupp.degree_apply, Finsupp.sum]
        show ∑ a, Finsupp.equivFunOnFinite m a ≤ N
        rw [← hsum, ← hdegsum]
        exact hm
      · rintro ⟨c, hc, rfl⟩
        show (Finsupp.degree (Finsupp.equivFunOnFinite.symm c) : ℕ) ≤ N
        have hsum := Finsupp.equivFunOnFinite_symm_sum c
        have hdegsum : (Finsupp.degree (Finsupp.equivFunOnFinite.symm c) : ℕ) =
            (Finsupp.equivFunOnFinite.symm c).sum (fun _ n => n) := by
          simp [Finsupp.degree_apply, Finsupp.sum]
        rw [hdegsum, hsum]
        exact hc
    rw [himg]
    exact (TauCeti.finite_setOf_sum_le K N).image Finsupp.equivFunOnFinite.symm
  have hbulkFin : ∀ B : ℝ, {m : K →₀ ℕ | bulkWeight m ≤ B}.Finite := by
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine (hsumFin N).subset ?_
    intro m hm
    show (Finsupp.degree m : ℕ) ≤ N
    have h1 : ((Finsupp.degree m : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt hm hN
    exact_mod_cast le_of_lt h1
  have hρfin : ∀ B : ℝ,
      {p : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) | p.1 ∈ Wdeg ∧ ρ p ≤ B}.Finite := by
    intro B
    refine ((hEfin (B + 1)).prod (hbulkFin B)).subset ?_
    rintro ⟨q, m⟩ ⟨hqmem, hle⟩
    have hEnn : 0 ≤ E q := hEnonneg q hqmem
    have hbulk_nn : 0 ≤ bulkWeight m := by
      change (0 : ℝ) ≤ ((Finsupp.degree m : ℕ) : ℝ)
      exact Nat.cast_nonneg _
    have hle' : E q + bulkWeight m ≤ B := hle
    refine Set.mem_prod.mpr ⟨⟨hqmem, by linarith⟩, ?_⟩
    show bulkWeight m ≤ B
    linarith
  exact ⟨ρ, hρpos, hρfin⟩

end HodgeAtoms
