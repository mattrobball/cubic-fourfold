module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Vertical pasting of 2-Cartesian squares of stacks in groupoids, retaining the exact pasted
commutativity 2-cell. -/
@[blueprint "two_cartesian_square_paste_exact"]
theorem twoCartesianSquare_paste_exact {A A' B C C' D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    {mA : StackInGroupoids.Hom A' A} {left' : StackInGroupoids.Hom A' C'}
    {mC : StackInGroupoids.Hom C' C}
    (sq₁ : TwoCartesianSquare right bottom)
    (hA₁ : sq₁.apex = A.toSchPseudofunctor) (hf₁ : HEq sq₁.fst top) (hs₁ : HEq sq₁.snd left)
    (sq₂ : TwoCartesianSquare left mC)
    (hA₂ : sq₂.apex = A'.toSchPseudofunctor) (hf₂ : HEq sq₂.fst mA) (hs₂ : HEq sq₂.snd left')
    (β : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom))
    (hβ : HEq sq₁.comm β)
    (α : @Iso (A'.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (mA.vcomp left) (left'.vcomp mC))
    (hα : HEq sq₂.comm α) :
    ∃ sq : TwoCartesianSquare right (mC.vcomp bottom),
      sq.apex = A'.toSchPseudofunctor ∧
      HEq sq.fst (mA.vcomp top) ∧
      HEq sq.snd left' ∧
      HEq sq.comm (show @Iso (A'.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((mA.vcomp top).vcomp right) (left'.vcomp (mC.vcomp bottom)) from
        Pseudofunctor.StrongTrans.associator mA top right ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA β ≪≫
          (Pseudofunctor.StrongTrans.associator mA left bottom).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α bottom ≪≫
          Pseudofunctor.StrongTrans.associator left' mC bottom) := by
  classical
  rcases sq₁ with ⟨hB, hD, _, P, k, l, β₀, hβ₀⟩
  change P = A.toSchPseudofunctor at hA₁
  subst P
  change HEq k top at hf₁
  change HEq l left at hs₁
  cases eq_of_heq hf₁
  cases eq_of_heq hs₁
  cases eq_of_heq hβ
  rcases sq₂ with ⟨_, _, hC', Q, i, j, α₀, hα₀⟩
  change Q = A'.toSchPseudofunctor at hA₂
  subst Q
  change HEq i mA at hf₂
  change HEq j left' at hs₂
  cases eq_of_heq hf₂
  cases eq_of_heq hs₂
  cases eq_of_heq hα
  let cell : @Iso (A'.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((mA.vcomp top).vcomp right) (left'.vcomp (mC.vcomp bottom)) :=
    Pseudofunctor.StrongTrans.associator mA top right ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA β₀ ≪≫
      (Pseudofunctor.StrongTrans.associator mA left bottom).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α₀ bottom ≪≫
      Pseudofunctor.StrongTrans.associator left' mC bottom
  refine ⟨{
    isGroupoidValued_source := hB
    isGroupoidValued_target := hD
    isGroupoidValued_base := hC'
    apex := A'.toSchPseudofunctor
    fst := mA.vcomp top
    snd := left'
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  let a := (mA.app t).toFunctor
  let u := (left'.app t).toFunctor
  let p := (left.app t).toFunctor
  let c := (mC.app t).toFunctor
  let d := (top.app t).toFunctor
  let f := (right.app t).toFunctor
  let g := (bottom.app t).toFunctor
  let αt : a ⋙ p ≅ u ⋙ c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₀ t)
  let βt : d ⋙ f ≅ p ⋙ g := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β₀ t)
  let cellt : (a ⋙ d) ⋙ f ≅ u ⋙ (c ⋙ g) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (a ⋙ d) u f (c ⋙ g) cellt).IsEquivalence
  have : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison d p f g βt).IsEquivalence :=
    hβ₀ b
  have heq : cellt = Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller a u p c αt d f g βt := by
    ext x
    simp only [cellt, αt, βt, Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller,
      NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t ≫
      mA.app t ◁ β₀.hom.as.app t ≫
      (Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t ≫
      α₀.hom.as.app t ▷ bottom.app t ≫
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
    a u p c αt d f g βt).2 (hα₀ b)

end HodgeAtoms.Stack
