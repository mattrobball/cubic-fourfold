module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isFinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isFinitePresentation

public section
namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option linter.style.haveILetI false in
/-- The module pull-back of a finite locally free sheaf of modules along the induced étale ringed-topos morphism is finitely presented. -/
@[blueprint "local_presentation_restriction_pullback_isFinitePresentation"]
theorem localPresentation_restriction_pullback_isFinitePresentation
    {V V' : Scheme.{u}}
    (hV : IsDeligneMumford (schemeStack V))
    (hV' : IsDeligneMumford (schemeStack V'))
    (f : StackInGroupoids.Hom (schemeStack V') (schemeStack V))
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) M) :
    SheafOfModules.isFinitePresentation
      (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism f hV hV')).obj M) := by
  -- `isFiniteLocallyFree` is `isLocallyFree ⊓ isFinitePresentation`.
  have hFP : SheafOfModules.isFinitePresentation
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) M := hM.2
  set φ := inducedEtaleRingedToposMorphism f hV hV' with hφ
  -- Reproduce the `letI`s of `modulePullback` so the unfolding synthesises.
  let α := (sheafCompose (etaleTopology (schemeStack V').toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology (schemeStack V').toSchPseudofunctor)).inv.app
      (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  -- `modulePullback φ` unfolds (definitionally) to `moduleInverseImage φ.geometric _ ⋙ E`.
  change SheafOfModules.isFinitePresentation
      (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
      ((moduleInverseImage φ.geometric
          (structureSheafCommRing (schemeStack V).toSchPseudofunctor) ⋙
        SheafOfModules.pullback (F := 𝟭 _) (J := _) (K := _) α).obj M)
  exact scalarExtension_isFinitePresentation α _
    (moduleInverseImage_isFinitePresentation φ.geometric
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor) M hFP)

end HodgeAtoms
