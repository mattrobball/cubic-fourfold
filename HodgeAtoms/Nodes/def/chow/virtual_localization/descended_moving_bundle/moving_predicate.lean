module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.moving_predicate_base
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion.by_underlying.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

seal DerivedCategory.Q

attribute [local instance high] TauCeti.Ring.IsNagata.toIsNoetherian
attribute [local implicit_reducible] StackOver.toOver EquivariantDMStack.restrictGroup
set_option backward.isDefEq.respectTransparency true

/-- A property of the inclusion and the condition specifying a module map by its derived
image holds for the underlying action map with the condition of being the moving differential. -/
theorem movingDifferentialPredicate {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (P : ∀ i : StackOver.Hom (OnBase D.inclusion.stack) (OnBase D.space.stack),
      ((R.moving.bundles.complex.X 0 ⟶ (dmModulePullback i.left D.space.isDM.1
        D.inclusion.isDM.1).obj (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)) →
        Prop) → Prop)
    (h : P D.underlyingInclusion (fun f =>
      DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map f) =
          R.moving.degreeZeroToComplex ≫ D.restrictedToDifferentials)) :
    P (trivialActionUnderlyingMap D.inclusion.stack D.ambient D.inclusion.equivariant)
      (fun f => f = descendedMovingDifferential R) := by
  have key := movingDifferentialPredicate_base R P h
  have hs := descendedMovingDifferential_spec R
  dsimp +instances only [StackOver.toOver, EquivariantDMStack.toStackOver,
    TorusObstructionFixedData.ambient, EquivariantDMStack.restrictGroup,
    trivialActionUnderlyingMap] at key hs ⊢
  with_reducible exact key _ hs

end HodgeAtoms
