module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_push_pull.cap_naturality
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Poincaré pushforward of pullback is the identity for proper birational maps. -/
@[blueprint "blowdown_push_pull"]
theorem blowdown_push_pull
    (X Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [ConnectedSpace X.left] [ConnectedSpace Y.left]
    [IsLocallyNoetherian X.left] [IsLocallyNoetherian Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [Smooth X.hom] [Smooth Y.hom]
    [SmoothOfRelativeDimension 4 X.hom] [SmoothOfRelativeDimension 4 Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hbirational : Scheme.BirationalOver f.left (𝟙 Y.left)) (hk : 2 ≤ 4)
    (α : ↥((TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4)) :
    (smoothProjectivePoincareDuality Y 4 2 hk).toLinearMap
        (AlgebraicTopology.Singular.homologyMap ℚ (2 * 2) (complexAnalytification.map f)
          ((smoothProjectivePoincareDuality X 4 2 hk).symm.toLinearMap
            ((TopCat.singularCohomologyMap (complexAnalytification.map f) 4).hom α))) =
      α := by
  have hX := smoothProjectivePoincareDuality_eq_cap X 4 2 hk
  have hY := smoothProjectivePoincareDuality_eq_cap Y 4 2 hk
  have hcap := complexPointRationalCap_push_pull_of_birational X Y 4 f hbirational 2 hk α
  rw [← hX, ← hY] at hcap
  exact (congrArg (smoothProjectivePoincareDuality Y 4 2 hk) hcap).trans
    ((smoothProjectivePoincareDuality Y 4 2 hk).apply_symm_apply α)

end HodgeAtoms
