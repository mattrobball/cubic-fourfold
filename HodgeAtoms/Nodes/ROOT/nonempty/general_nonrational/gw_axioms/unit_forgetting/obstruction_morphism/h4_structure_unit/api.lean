module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
import all HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms

universe u

attribute [local instance] _root_.Child1

/-- Cancel the pullback identification of structure sheaves from the
direct-image unit to recover invertibility of the adjunction unit. -/
theorem isIso_unit_of_derivedStructureSheafPushforwardUnit {X Y : StackInGroupoids.{u}}
    (ρ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (h : IsIso (derivedStructureSheafPushforwardUnit ρ hX hY).2) :
    IsIso ((derivedPullbackDirectImageAdjunction
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ρ hY hX)).derivedAdj.unit.app
      ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))))) := by
  have := etaleStructureSheafPullback_isIso ρ hY hX
  change IsIso (((derivedPullbackDirectImageAdjunction
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ρ hY hX)).derivedAdj.homEquiv _ _)
      (etaleStructureSheafPullback ρ hY hX)) at h
  rw [Adjunction.homEquiv_unit] at h
  exact IsIso.of_isIso_comp_right _ (unboundedTotalDirectImage
    (inducedEtaleRingedToposMorphism ρ hY hX) |>.map (etaleStructureSheafPullback ρ hY hX))

end HodgeAtoms
