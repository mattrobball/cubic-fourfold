module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
import all HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] _root_.Child1

/-- The canonical pullback map on structure sheaves of small étale sites is an isomorphism in the
derived category. -/
theorem etaleStructureSheafPullback_isIso {S T : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom T S) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    IsIso (etaleStructureSheafPullback a hS hT) := by
  let := modulePullbackMonoidal (structureSheafCommRing S.toSchPseudofunctor)
    (structureSheafCommRing T.toSchPseudofunctor) (inducedEtaleRingedToposMorphism a hS hT)
  have := structureSheafUnit_singleComparison_isIso (inducedEtaleRingedToposMorphism a hS hT)
  rw [etaleStructureSheafPullback_def]
  infer_instance

/-- The derived direct-image map on structure sheaves is invertible as soon as the unit of the
derived adjunction is invertible at the structure sheaf of the target. -/
theorem isIso_derivedStructureSheafPushforwardUnit_of_unit {X Y : StackInGroupoids.{u}}
    (ρ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (h : IsIso ((derivedPullbackDirectImageAdjunction
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ρ hY hX)).derivedAdj.unit.app
      ((DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))))) :
    IsIso (derivedStructureSheafPushforwardUnit ρ hX hY).2 := by
  have := etaleStructureSheafPullback_isIso ρ hY hX
  change IsIso (((derivedPullbackDirectImageAdjunction
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ρ hY hX)).derivedAdj.homEquiv _ _)
      (etaleStructureSheafPullback ρ hY hX))
  rw [Adjunction.homEquiv_unit]
  infer_instance

end HodgeAtoms
