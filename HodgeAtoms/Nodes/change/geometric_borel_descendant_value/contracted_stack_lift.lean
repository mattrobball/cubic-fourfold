module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- In a 2-cartesian square of stacks, an object of the 2-fibre product over a scheme lifts
to the upper-left corner. -/
theorem exists_lift_of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) (T : Scheme.{u})
    (z1 : B.toSchPseudofunctor.obj ⟨op T⟩)
    (z2 : C.toSchPseudofunctor.obj ⟨op T⟩)
    (γ : (right.app ⟨op T⟩).toFunctor.obj z1 ≅
      (bottom.app ⟨op T⟩).toFunctor.obj z2) :
    ∃ y : A.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((top.app ⟨op T⟩).toFunctor.obj y ≅ z1) ∧
      Nonempty ((left.app ⟨op T⟩).toFunctor.obj y ≅ z2) := by
  obtain ⟨cell, hcell⟩ := hsq.exists_lift_isEquivalence
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    right bottom top left cell).app ⟨op T⟩).toFunctor
  have : L.IsEquivalence := hcell (op T)
  let m : Limits.CategoricalPullback (right.app ⟨op T⟩).toFunctor
      (bottom.app ⟨op T⟩).toFunctor := ⟨z1, z2, γ⟩
  let y := L.objPreimage m
  let e := L.objObjPreimageIso m
  let iso1 : (top.app ⟨op T⟩).toFunctor.obj y ≅ z1 :=
    (Limits.CategoricalPullback.π₁ (right.app ⟨op T⟩).toFunctor
      (bottom.app ⟨op T⟩).toFunctor).mapIso e
  let iso2 : (left.app ⟨op T⟩).toFunctor.obj y ≅ z2 :=
    (Limits.CategoricalPullback.π₂ (right.app ⟨op T⟩).toFunctor
      (bottom.app ⟨op T⟩).toFunctor).mapIso e
  exact ⟨y, ⟨iso1⟩, ⟨iso2⟩⟩

end HodgeAtoms.Stack
