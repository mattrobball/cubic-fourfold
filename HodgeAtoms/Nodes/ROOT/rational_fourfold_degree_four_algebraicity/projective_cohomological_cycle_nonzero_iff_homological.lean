module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- In degree two on a smooth projective fourfold, Poincaré duality preserves whether a cycle
class is zero. -/
@[blueprint "projective_cohomological_cycle_nonzero_iff_homological"]
theorem projectiveCohomologicalCycleNonzero_iff_homological
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension 4 X.hom]
    (c : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (2 : ℤ))) :
    projectiveCohomologicalClass X 4 2 c ≠ 0 ↔ projectiveCycleClass X 2 c ≠ 0 := by
  change (smoothProjectivePoincareDuality X 4 2 (by omega)).toLinearMap
      (projectiveCycleClass X 2 c) ≠ 0 ↔ projectiveCycleClass X 2 c ≠ 0
  constructor
  · intro h hc
    apply h
    simp [hc]
  · intro h hc
    apply h
    exact (smoothProjectivePoincareDuality X 4 2 (by omega)).injective (by simpa using hc)

end HodgeAtoms
