module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback

public section

namespace HodgeAtoms

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

/-- The DM derived pullback along `g` is the total left derived module pullback along the
induced small étale ringed-topos morphism of `g`. -/
theorem dmStackDerivedPullback_eq
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    dmStackDerivedPullback g hX hX' =
      Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX') :=
  rfl

end HodgeAtoms
