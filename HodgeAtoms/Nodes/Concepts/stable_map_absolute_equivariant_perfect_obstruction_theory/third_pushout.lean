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
/-- A comparison sending the intermediate algebra through its augmentation factors
through the simplicial pushout of the top algebra along that augmentation. -/
@[blueprint "HodgeAtoms.Stack.towerThirdPushout"]
theorem towerThirdPushout {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R)
    (Z : SimplicialObject (Over (Under.mk b))) :
    let Y := towerStages a b
    ∀ (ψ : ∀ n, (Y.obj n).left.right.right ⟶ (Z.obj n).left.right),
    (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) →
    (∀ n, ψ n ≫ (Z.obj n).hom.right = (Y.obj n).hom.right.right) →
    (∀ n, (Y.obj n).left.hom.right ≫ ψ n = (Y.obj n).hom.left.right ≫ (Z.obj n).left.hom) →
    ∃ (B : SimplicialObject (Over (Under.mk b)))
      (ι : ∀ n, (Y.obj n).left.right.right ⟶ (B.obj n).left.right) (f : B ⟶ Z),
      (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ι m = ι n ≫ (B.map θ).left.right) ∧
      (∀ n, ι n ≫ (B.obj n).hom.right = (Y.obj n).hom.right.right) ∧
      (∀ n, IsPushout (Y.obj n).left.hom.right (Y.obj n).hom.left.right (ι n) (B.obj n).left.hom) ∧
      (∀ n, ι n ≫ (f.app n).left.right = ψ n) := by
  intro Y ψ hn he hc
  let L := Y ⋙ Over.forget _ ⋙ Arrow.leftFunc ⋙ Under.forget _
  let Q := Y ⋙ Over.forget _ ⋙ Arrow.rightFunc ⋙ Under.forget _
  let W := Z ⋙ Over.forget _ ⋙ Under.forget _
  let p : L ⟶ Q := { app n := (Y.obj n).left.hom.right
                     naturality := fun _ _ θ => congrArg (fun k => k.right) (Y.map θ).left.w }
  let q : L ⟶ (Functor.const _).obj P := {
    app n := (Y.obj n).hom.left.right
    naturality := by
      intro n m θ
      erw [Functor.const_obj_map, Category.comp_id]
      exact congrArg (fun k => k.left.right) (Over.w (Y.map θ)) }
  let v : Q ⟶ W := { app := ψ, naturality := fun _ _ θ => hn θ }
  let j : (Functor.const _).obj P ⟶ W := {
    app n := (Z.obj n).left.hom
    naturality := by
      intro n m θ
      erw [Functor.const_obj_map, Category.id_comp]
      exact (Under.w (Z.map θ).left).symm }
  let D := pushout p q
  let i : Q ⟶ D := pushout.inl p q
  let l : (Functor.const _).obj P ⟶ D := pushout.inr p q
  let g : D ⟶ W := pushout.desc v j (NatTrans.ext (funext hc))
  have gi (n) : i.app n ≫ g.app n = ψ n := NatTrans.congr_app (pushout.inl_desc _ _ _) n
  have gl (n) : l.app n ≫ g.app n = (Z.obj n).left.hom :=
    NatTrans.congr_app (pushout.inr_desc _ _ _) n
  let H := Under.lift D l
  let k (n) : H.obj n ⟶ (Z.obj n).left := Under.homMk (g.app n) (gl n)
  have kn {n m} (θ : n ⟶ m) : H.map θ ≫ k m = k n ≫ (Z.map θ).left := by
    ext1
    exact g.naturality θ
  let B := H.toOver (Under.mk b) (fun n => k n ≫ (Z.obj n).hom) (by
    intro m n θ
    rw [← Category.assoc, kn, Category.assoc, Over.w])
  let f : B ⟶ Z := {
    app n := Over.homMk (k n) rfl
    naturality := fun _ _ θ => by ext1; exact kn θ }
  refine ⟨B, i.app, f, fun θ => i.naturality θ, ?_, ?_, gi⟩
  · intro n
    change i.app n ≫ g.app n ≫ (Z.obj n).hom.right = _
    rw [← Category.assoc, gi, he]
  · intro n
    exact (IsPushout.of_hasPushout p q).map ((evaluation _ _).obj n)

end HodgeAtoms.Stack
