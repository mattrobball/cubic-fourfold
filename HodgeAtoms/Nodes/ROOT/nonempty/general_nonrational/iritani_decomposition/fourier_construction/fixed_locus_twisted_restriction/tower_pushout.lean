module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Base change the top ring of a tower along the augmentation of its
intermediate ring, functorially in all towers over the same target. -/
theorem bigJFixed_tower_pushout {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    ∃ (F : Over (towerTarget a b) ⥤ Over (Under.mk b))
      (ι : ∀ Y, Y.left.right.right ⟶ (F.obj Y).left.right),
      (∀ {Y Z : Over (towerTarget a b)} (f : Y ⟶ Z), f.left.right.right ≫ ι Z = ι Y ≫ (F.map f).left.right) ∧
      (∀ Y, ι Y ≫ (F.obj Y).hom.right = Y.hom.right.right) ∧
      ∀ Y, IsPushout Y.left.hom.right Y.hom.left.right (ι Y) (F.obj Y).left.hom := by
  let I := Over (towerTarget a b)
  let L := Over.forget (towerTarget a b) ⋙ Arrow.leftFunc ⋙ Under.forget _
  let Q := Over.forget (towerTarget a b) ⋙ Arrow.rightFunc ⋙ Under.forget _
  let p : L ⟶ Q := { app Y := Y.left.hom.right
                     naturality := fun _ _ f => congrArg (fun k => k.right) f.left.w }
  let q : L ⟶ (Functor.const I).obj P := {
    app Y := Y.hom.left.right
    naturality := by
      intro Y Z f
      erw [Functor.const_obj_map, Category.comp_id]
      exact congrArg (fun k => k.left.right) (Over.w f) }
  let v : Q ⟶ (Functor.const I).obj R := {
    app Y := Y.hom.right.right
    naturality := by
      intro Y Z f
      erw [Functor.const_obj_map, Category.comp_id]
      exact congrArg (fun k => k.right.right) (Over.w f) }
  let j := (Functor.const I).map b
  have e : p ≫ v = q ≫ j := by
    apply NatTrans.ext
    funext Y
    exact congrArg (fun k => k.right) Y.hom.w.symm
  let D := pushout p q
  let i : Q ⟶ D := pushout.inl p q
  let l : (Functor.const I).obj P ⟶ D := pushout.inr p q
  let g : D ⟶ (Functor.const I).obj R := pushout.desc v j e
  let H := Under.lift D l
  let k (Y : I) : H.obj Y ⟶ Under.mk b :=
    Under.homMk (g.app Y) (NatTrans.congr_app (pushout.inr_desc _ _ e) Y)
  let F := H.toOver (Under.mk b) k (by
    intro Y Z f
    ext1
    exact (g.naturality f).trans (Category.comp_id _))
  refine ⟨F, i.app, fun f => i.naturality f, fun Y =>
    NatTrans.congr_app (pushout.inl_desc _ _ e) Y, ?_⟩
  intro Y
  exact (IsPushout.of_hasPushout p q).map ((evaluation _ _).obj Y)

end HodgeAtoms.Stack
