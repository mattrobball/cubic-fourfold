module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFinitePresentation

@[expose] public section
namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The module pull-back of a finite locally free sheaf of modules along the induced étale
ringed-topos morphism of a morphism of scheme charts is finite locally free. -/
@[blueprint "local_presentation_restriction_pullback_isFiniteLocallyFree"]
theorem localPresentation_restriction_pullback_isFiniteLocallyFree
    {V V' : Scheme.{u}}
    (hV : IsDeligneMumford (schemeStack V))
    (hV' : IsDeligneMumford (schemeStack V'))
    (f : StackInGroupoids.Hom (schemeStack V') (schemeStack V))
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) M) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism f hV hV')).obj M) := by
  refine (ObjectProperty.prop_inf_iff
        (SheafOfModules.isLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor)))
        (SheafOfModules.isFinitePresentation
          (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor)))
        (((structureSheafCommRing (schemeStack V).toSchPseudofunctor).modulePullback
              (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism f hV hV')).obj
          M)).mpr ?_
  constructor
  · exact localPresentation_restriction_pullback_isLocallyFree hV hV' f M hM
  · exact localPresentation_restriction_pullback_isFinitePresentation hV hV' f M hM

end HodgeAtoms
