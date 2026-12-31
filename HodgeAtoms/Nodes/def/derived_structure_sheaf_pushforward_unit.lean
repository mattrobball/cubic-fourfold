module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] _root_.Child1

universe u

namespace HodgeAtoms

/-- The derived direct-image object and the map adjoint to the canonical pullback map
on structure sheaves for a morphism of Deligne–Mumford stacks on their small étale sites.
The coefficient sheaves are the underlying ring sheaves of the commutative structure sheaves. -/
@[blueprint "def.derived_structure_sheaf_pushforward_unit"]
noncomputable def derivedStructureSheafPushforwardUnit
    {X Y : StackInGroupoids.{u}} (ρ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    Σ K : DerivedCategory
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))),
      (DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) ⟶ K := by
  let φ := inducedEtaleRingedToposMorphism ρ hY hX
  let adj := CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
    (structureSheafCommRing Y.toSchPseudofunctor)
    (structureSheafCommRing X.toSchPseudofunctor) φ
  let α := etaleStructureSheafPullback ρ hY hX
  exact ⟨(HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))),
    adj.derivedAdj.homEquiv _ _ α⟩

end HodgeAtoms
