module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_pullback_is_locally_free

public section
namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The module pull-back of a finite locally free sheaf of modules along the induced étale ringed-topos morphism is locally free. -/
@[blueprint "local_presentation_restriction_pullback_isLocallyFree"]
theorem localPresentation_restriction_pullback_isLocallyFree
    {V V' : Scheme.{u}}
    (hV : IsDeligneMumford (schemeStack V))
    (hV' : IsDeligneMumford (schemeStack V'))
    (f : StackInGroupoids.Hom (schemeStack V') (schemeStack V))
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) M) :
    SheafOfModules.isLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V').toSchPseudofunctor))
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism f hV hV')).obj M) := by
  letI := etaleSite_hasPullbacks (schemeStack V).toSchPseudofunctor
  obtain ⟨q, hq, hq'⟩ := (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).mp hM
  let _ := hq
  let _ := hq'
  exact isLocallyFree_modulePullback
    (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
    (structureSheafCommRing (schemeStack V').toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism f hV hV') M q

end HodgeAtoms
