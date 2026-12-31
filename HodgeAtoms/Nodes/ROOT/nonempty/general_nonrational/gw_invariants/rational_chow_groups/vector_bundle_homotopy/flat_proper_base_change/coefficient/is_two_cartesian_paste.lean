module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Vertical pasting of 2-Cartesian squares of stacks in groupoids: if
`(top, left, right, bottom)` is 2-Cartesian and the apex square
`(mA, left', left, mC)` over `left` and `mC` is 2-Cartesian, then the pasted
square `(mA ≫ top, left', right, mC ≫ bottom)` is 2-Cartesian. At every test
scheme the comparison functor of the pasted square is the composite of the
two comparison equivalences with the pullback-pasting equivalence of
categories. Step of `finite_chart_two_cartesian_restrict`, where the apex
square is the scheme pullback of an open restriction. -/
@[blueprint "is_two_cartesian_paste"]
theorem isTwoCartesian_paste_left {A A' B C C' D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    {mA : StackInGroupoids.Hom A' A} {left' : StackInGroupoids.Hom A' C'}
    {mC : StackInGroupoids.Hom C' C} {bottom' : StackInGroupoids.Hom C' D}
    {top' : StackInGroupoids.Hom A' B}
    (hcart : IsTwoCartesian top left right bottom)
    (hapex : IsTwoCartesian mA left' left mC)
    (htop : top' = mA.vcomp top) (hbot : bottom' = mC.vcomp bottom) :
    IsTwoCartesian top' left' right bottom' := by
  subst top' bottom'
  classical
  obtain ⟨⟨hB, hD, _, P, k, l, β, hβ⟩, hP, hk, hl⟩ := hcart
  change P = A.toSchPseudofunctor at hP
  subst P
  change HEq k top at hk
  change HEq l left at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  obtain ⟨⟨_, _, hC', Q, i, j, α, hα⟩, hQ, hi, hj⟩ := hapex
  change Q = A'.toSchPseudofunctor at hQ
  subst Q
  change HEq i mA at hi
  change HEq j left' at hj
  cases eq_of_heq hi
  cases eq_of_heq hj
  let cell : @Iso (A'.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((mA.vcomp top).vcomp right) (left'.vcomp (mC.vcomp bottom)) :=
    Pseudofunctor.StrongTrans.associator mA top right ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA β ≪≫
      (Pseudofunctor.StrongTrans.associator mA left bottom).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α bottom ≪≫
      Pseudofunctor.StrongTrans.associator left' mC bottom
  refine ⟨{
    isGroupoidValued_source := hB
    isGroupoidValued_target := hD
    isGroupoidValued_base := hC'
    apex := A'.toSchPseudofunctor
    fst := mA.vcomp top
    snd := left'
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  let a := (mA.app t).toFunctor
  let u := (left'.app t).toFunctor
  let p := (left.app t).toFunctor
  let c := (mC.app t).toFunctor
  let d := (top.app t).toFunctor
  let f := (right.app t).toFunctor
  let g := (bottom.app t).toFunctor
  let αt : a ⋙ p ≅ u ⋙ c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α t)
  let βt : d ⋙ f ≅ p ⋙ g := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  let cellt : (a ⋙ d) ⋙ f ≅ u ⋙ (c ⋙ g) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (a ⋙ d) u f (c ⋙ g) cellt).IsEquivalence
  have : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison d p f g βt).IsEquivalence :=
    hβ b
  have heq : cellt = Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller a u p c αt d f g βt := by
    ext x
    simp only [cellt, αt, βt, Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller,
      NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t ≫
      mA.app t ◁ β.hom.as.app t ≫
      (Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t ≫
      α.hom.as.app t ▷ bottom.app t ≫
      (Pseudofunctor.StrongTrans.associator left' mC bottom).hom.as.app t).toNatTrans.app x = _
    repeat' erw [Cat.Hom₂.comp_app]
    have htopAssoc :
        ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t).toNatTrans.app x =
          𝟙 ((right.app t).toFunctor.obj ((top.app t).toFunctor.obj (a.obj x))) := by
      change (Bicategory.associator (mA.app t) (top.app t) (right.app t)).hom.toNatTrans.app x = _
      exact Cat.associator_hom_app _ _ _ x
    have hmiddleAssoc :
        ((Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t).toNatTrans.app x =
          𝟙 (g.obj (p.obj (a.obj x))) := by
      change (Bicategory.associator (mA.app t) (left.app t) (bottom.app t)).inv.toNatTrans.app x = _
      exact Cat.associator_inv_app _ _ _ x
    have hbottomAssoc :
        ((Pseudofunctor.StrongTrans.associator left' mC bottom).hom.as.app t).toNatTrans.app x =
          𝟙 (g.obj (c.obj (u.obj x))) := by
      change (Bicategory.associator (left'.app t) (mC.app t) (bottom.app t)).hom.toNatTrans.app x = _
      exact Cat.associator_hom_app _ _ _ x
    erw [htopAssoc, Cat.whiskerLeft_app, hmiddleAssoc, Cat.whiskerRight_app, hbottomAssoc]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  rw [heq]
  exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
    a u p c αt d f g βt).2 (hα b)

end HodgeAtoms.Stack
