module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_locus
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import TauCeti.AlgebraicTopology.Cohomology.Excision
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- Excision identifies the relative cohomology of the last-point pair in the finite Borel stage
with the relative cohomology of the punctured complex vector-space product pair. -/
@[blueprint "finite_model_last_point_pair_excision"]
theorem finiteModelLastPointPair_excision {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (k n : ℕ) :
    Nonempty ((TopPair.ofSubset (X := borelApproximation Y (k + 1))
      (finiteModelLastPointLocus Y (k + 1))ᶜ).singularCohomology (ModuleCat.of R R) R M n ≅
    (TauCeti.prodThomPair Y
      (ULift (EuclideanSpace ℂ (Fin (k + 1))))).singularCohomology (ModuleCat.of R R) R M n) := by
  classical
  letI : MulAction ℂˣ (Units.nonZeroSubMul ℂ (Fin (k + 2) → ℂ)) := SubMulAction.mulAction _
  -- The last-point locus is closed: its complement is the borel head set.
  have hZopen : IsOpen (finiteModelLastPointLocus Y (k + 1))ᶜ := by
    have hset : borelHeadSet Y k = (finiteModelLastPointLocus Y (k + 1))ᶜ :=
      borelHeadSet_eq_finiteModelLastPointLocus_compl Y k
    rw [← hset]
    exact isOpen_borelHeadSet Y k
  have hZcl : IsClosed (finiteModelLastPointLocus Y (k + 1)) := by
    rw [← compl_compl (finiteModelLastPointLocus Y (k + 1))]
    exact hZopen.isClosed_compl
  -- The chart of the Borel stage over the last coordinate, an open embedding.
  have hchartE : Topology.IsOpenEmbedding (borelChart Y k) := isOpenEmbedding_borelChart Y k
  -- The locus lies in the range of the chart.
  have hZU : finiteModelLastPointLocus Y (k + 1) ⊆ Set.range (borelChart Y k) := by
    intro x hx
    simp only [finiteModelLastPointLocus, Set.mem_ofPred_eq] at hx
    obtain ⟨e, y, rfl, hzero⟩ := hx
    have hlast : e.1 (Fin.last (k + 1)) ≠ 0 := by
      intro h
      exact e.2 (by
        funext i
        rcases Nat.lt_or_ge i.val (k + 1) with hi | hi
        · exact hzero i hi
        · have hidx : i.val = k + 1 := by have := i.isLt; omega
          rw [show i = Fin.last (k + 1) from Fin.ext hidx]
          exact h)
    exact ⟨borelChartInv Y k (e, y),
      (mk_eq_borelChart_borelChartInv Y (e, y) hlast).symm⟩
  -- On the chart, the locus is exactly the zero section.
  have hchartZ : ∀ p : Y × ULift (Fin (k + 1) → ℂ),
      borelChart Y k p ∈ finiteModelLastPointLocus Y (k + 1) ↔ p.2.down = 0 := by
    intro p
    constructor
    · intro hmem
      simp only [finiteModelLastPointLocus, Set.mem_ofPred_eq] at hmem
      obtain ⟨e, y', heq, hzero⟩ := hmem
      obtain ⟨t, ht⟩ := Quotient.exact heq
      have hcoord : ∀ i : Fin (k + 2), (t : ℂ) * e.1 i = (borelChartVec p.2.down).1 i := by
        intro i
        have ht' := congrArg Prod.fst ht
        have ht'' := congrArg Subtype.val ht'
        change (t : ℂ) • e.1 = (borelChartVec p.2.down).1 at ht''
        have hi := congrFun ht'' i
        simpa only [Pi.smul_apply, smul_eq_mul] using hi
      funext i
      have hsnoc : ∀ j : Fin (k + 1), (borelChartVec p.2.down).1 j.castSucc = p.2.down j := by
        intro j
        rw [show (borelChartVec p.2.down).1 = Fin.snoc (α := fun _ => ℂ) p.2.down 1 from rfl,
          Fin.snoc_castSucc]
      rw [← hsnoc i, ← hcoord i.castSucc, hzero i.castSucc (by simpa using i.isLt)]
      simp
    · intro h0
      refine ⟨borelChartVec p.2.down, p.1, rfl, fun i hi => ?_⟩
      have he : i = (⟨i.val, hi⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
      rw [show (borelChartVec p.2.down).1 = Fin.snoc (α := fun _ => ℂ) p.2.down 1 from rfl, he,
        Fin.snoc_castSucc]
      exact congrFun h0 _
  -- Excision: relative cohomology of the pair is that of the pair restricted to the chart range.
  have hexc : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (TopPair.excisionMap (Set.range (borelChart Y k))
        (finiteModelLastPointLocus Y (k + 1))ᶜ) n) :=
    TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset
      (R := ModuleCat.of R R) (k := R) (M := M) hchartE.isOpen_range hZcl hZU n
  -- The chart identifies the restricted pair with the product Thom pair.
  have ePair : TopPair.interPair (Set.range (borelChart Y k))
        (finiteModelLastPointLocus Y (k + 1))ᶜ ≅
      TauCeti.prodThomPair Y (ULift (EuclideanSpace ℂ (Fin (k + 1)))) := by
    set eF : ULift (Fin (k + 1) → ℂ) ≃ₜ ULift (EuclideanSpace ℂ (Fin (k + 1))) :=
      Homeomorph.ulift.trans ((PiLp.homeomorph 2 (fun _ : Fin (k + 1) => ℂ)).symm.trans
        (Homeomorph.ulift (X := EuclideanSpace ℂ (Fin (k + 1)))).symm) with heFdef
    have hsub : ∀ x : ↥(Set.range (borelChart Y k)),
        x ∈ (Subtype.val ⁻¹' (finiteModelLastPointLocus Y (k + 1))ᶜ :
          Set ↥(Set.range (borelChart Y k))) ↔
        ((hchartE.isEmbedding.toHomeomorph).symm.trans
          (Homeomorph.prodCongr (Homeomorph.refl Y) eF)) x ∈
          {p : Y × ULift (EuclideanSpace ℂ (Fin (k + 1))) | p.2 ≠ 0} := by
      have heFv : ∀ q : ULift (Fin (k + 1) → ℂ),
          eF q = ULift.up (WithLp.toLp 2 q.down) := by
        intro q
        rw [heFdef]
        rfl
      have hEu : ∀ w : Fin (k + 1) → ℂ,
          (ULift.up (WithLp.toLp 2 w) : ULift (EuclideanSpace ℂ (Fin (k + 1)))) = 0 ↔ w = 0 := by
        intro w
        constructor
        · intro h
          have h1 := congrArg ULift.down h
          have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin (k + 1)) => WithLp.ofLp z) h1
          exact h2
        · intro h
          rw [h]
          rfl
      intro x
      obtain ⟨p, hp⟩ : ∃ p, borelChart Y k p = x.val := x.property
      have hxE : x = ⟨borelChart Y k p, Set.mem_range_self p⟩ := Subtype.ext hp.symm
      subst hxE
      have hsymm : (hchartE.isEmbedding.toHomeomorph).symm
          (⟨borelChart Y k p, Set.mem_range_self p⟩ : ↥(Set.range (borelChart Y k))) = p :=
        Topology.IsEmbedding.toHomeomorph_symm_apply hchartE.isEmbedding p
      have hexpx : ((hchartE.isEmbedding.toHomeomorph).symm.trans
            (Homeomorph.prodCongr (Homeomorph.refl Y) eF))
          (⟨borelChart Y k p, Set.mem_range_self p⟩ : ↥(Set.range (borelChart Y k))) =
          (p.1, eF p.2) := by
        rw [Homeomorph.trans_apply, hsymm]
        rfl
      constructor
      · intro hmem
        have hmem' : borelChart Y k p ∈ (finiteModelLastPointLocus Y (k + 1))ᶜ := hmem
        rw [Set.mem_compl_iff, hchartZ p] at hmem'
        rw [hexpx, heFv]
        intro hz
        exact hmem' (hEu p.2.down |>.1 hz)
      · intro hmem
        rw [hexpx, heFv] at hmem
        have hmem'' : ULift.up (WithLp.toLp 2 p.2.down) ≠ 0 := hmem
        have hgoal : borelChart Y k p ∈ (finiteModelLastPointLocus Y (k + 1))ᶜ := by
          rw [Set.mem_compl_iff, hchartZ p]
          exact fun h => hmem'' (hEu p.2.down |>.2 h)
        exact hgoal
    exact TopPair.ofSubsetIso ((hchartE.isEmbedding.toHomeomorph).symm.trans
      (Homeomorph.prodCongr (Homeomorph.refl Y) eF)) hsub
  exact ⟨(asIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (TopPair.excisionMap (Set.range (borelChart Y k))
        (finiteModelLastPointLocus Y (k + 1))ᶜ) n)).trans
    (TopPair.singularCohomologyMapIso (ModuleCat.of R R) R M ePair n).symm⟩

end HodgeAtoms
