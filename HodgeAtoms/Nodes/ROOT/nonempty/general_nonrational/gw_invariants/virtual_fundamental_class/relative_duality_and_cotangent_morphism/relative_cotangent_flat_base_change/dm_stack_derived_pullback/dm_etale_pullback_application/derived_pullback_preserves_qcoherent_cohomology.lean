module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public section
namespace HodgeAtoms

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack

universe u

/-- Let `f : Y ⟶ X` be any morphism of algebraic spaces, and let `K` be an object of `D(O_X)`
on the small étale ringed topos of `X` such that `H^i(K)` is quasi-coherent for every integer `i`.
Then `H^i(Lf^* K)` is quasi-coherent on the small étale ringed topos of `Y` for every integer `i`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.derived_pullback_preserves_qcoherent_cohomology"]
theorem derived_pullback_preserves_qcoherent_cohomology
    {X Y : AlgSpace.{u}}
    (g : StackInGroupoids.Hom (ofAlgSpace Y) (ofAlgSpace X))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace Y).toSchPseudofunctor)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor))))
    (hK : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)))
          (c := ComplexShape.up ℤ) i).obj K)) :
    ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace Y).toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (ofAlgSpace Y).toSchPseudofunctor)))
          (c := ComplexShape.up ℤ) i).obj
          ((Sheaf.ringedToposTotalLeftPullback
            (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
            (structureSheafCommRing (ofAlgSpace Y).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g
              (algebraicSpace_isDeligneMumford X)
              (algebraicSpace_isDeligneMumford Y))).obj K)) := by
  exact HodgeAtoms.Stack.stacksTag08F4DerivedPullbackQcoh g
    (algebraicSpace_isDeligneMumford X) (algebraicSpace_isDeligneMumford Y) K hK

end HodgeAtoms
