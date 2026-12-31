module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open CategoryTheory

namespace HodgeAtoms

/-- A Borel insertion evaluated at a later finite stage pulls back to its earlier value,
including degrees outside the stability range of the earlier stage. -/
theorem borelStageRestriction_compatible
    (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    {s t : ℕ} (hst : s ≤ t) (x : BorelCohomologyRing Z ℂ) :
    ordinaryCohomologyPullback ℂ (finiteModelInclusion Z s t hst).hom
      (borelStageRestriction Z t x) = borelStageRestriction Z s x := by
  suffices (ordinaryCohomologyPullback ℂ (finiteModelInclusion Z s t hst).hom).toLinearMap.comp
      (borelStageRestriction Z t) = borelStageRestriction Z s from DFunLike.congr_fun this x
  apply DirectSum.linearMap_ext ℂ
  intro j
  apply LinearMap.ext
  intro a
  change ordinaryCohomologyPullback ℂ (finiteModelInclusion Z s t hst).hom
      (borelStageRestriction Z t (DirectSum.lof ℂ ℕ (borelRingFamily Z) j a)) =
    borelStageRestriction Z s (DirectSum.lof ℂ ℕ (borelRingFamily Z) j a)
  rw [borelStageRestriction_of, borelStageRestriction_of, Stack.ordinaryCohomologyPullback_lof]
  apply congrArg (fun y => DirectSum.lof ℂ ℕ (borelStageFamily Z s) j y)
  let p := fun {u v : ℕ} (h : u ≤ v) =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelInclusion Z u v h) j).hom
  have comp {u v w : ℕ} (h : u ≤ v) (k : v ≤ w) (y : borelStageFamily Z w j) :
      p h (p k y) = p (h.trans k) y := by
    have he := TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z u v h)
      (finiteModelInclusion Z v w k) j y
    rw [finiteModelInclusion_trans] at he
    exact he.symm
  have back {v : ℕ} (h : ¬ v ≤ j) :
      p (show j ≤ v by omega) (borelStageComponent Z v j a) = a := by
    rw [borelStageComponent_of_lt h]
    exact (LinearEquiv.ofBijective (p (show j ≤ v by omega))
      (finiteBorelCohomologyStability Z j v j (by omega) (by omega))).apply_symm_apply a
  change p hst (borelStageComponent Z t j a) = borelStageComponent Z s j a
  by_cases ht : t ≤ j
  · rw [borelStageComponent_of_le ht, borelStageComponent_of_le (hst.trans ht)]
    exact comp hst ht a
  by_cases hs : s ≤ j
  · rw [borelStageComponent_of_le hs]
    exact (comp hs (show j ≤ t by omega) _).symm.trans (congrArg (p hs) (back ht))
  have hj : j ≤ s := by omega
  apply (finiteBorelCohomologyStability Z j s j hj (by omega)).injective
  exact (comp hj hst _).trans ((back ht).trans (back hs).symm)

end HodgeAtoms
