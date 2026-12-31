module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism

@[expose] public section

set_option linter.style.haveILetI false

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v u' v'

variable {B : Type u} [Category.{v} B]


namespace PicardStackMorphism

variable {P Q L : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
variable {M : ∀ X, MonoidalCategory (P.obj X)}
  {N : ∀ X, MonoidalCategory (Q.obj X)}
  {O : ∀ X, MonoidalCategory (L.obj X)}
  {S : ∀ X, letI := M X; SymmetricCategory (P.obj X)}
  {T : ∀ X, letI := N X; SymmetricCategory (Q.obj X)}
  {U : ∀ X, letI := O X; SymmetricCategory (L.obj X)}
  {R : ∀ {X Y} (f : X ⟶ Y), letI := M X; letI := M Y; (P.map f).toFunctor.Monoidal}
  {R' : ∀ {X Y} (f : X ⟶ Y), letI := N X; letI := N Y; (Q.map f).toFunctor.Monoidal}
  {R'' : ∀ {X Y} (f : X ⟶ Y), letI := O X; letI := O Y; (L.map f).toFunctor.Monoidal}




open CategoryTheory.Bicategory in
/-- Reindex an additive morphism along a functor of bases. -/
def reindex {B' : Type*} [Category* B'] (k : B' ⥤ B)
    (a : PicardStackMorphism P Q M N S T R R') :
    PicardStackMorphism (k.toPseudofunctor.comp P) (k.toPseudofunctor.comp Q)
      (fun X => M (k.toPseudofunctor.obj X)) (fun X => N (k.toPseudofunctor.obj X))
      (fun X => S (k.toPseudofunctor.obj X)) (fun X => T (k.toPseudofunctor.obj X))
      (fun f => R (k.toPseudofunctor.map f)) (fun f => R' (k.toPseudofunctor.map f)) where
  toStrongTrans :=
    { app X := a.toStrongTrans.app (k.toPseudofunctor.obj X)
      naturality f := a.toStrongTrans.naturality (k.toPseudofunctor.map f)
      naturality_naturality θ := a.toStrongTrans.naturality_naturality (k.toPseudofunctor.map₂ θ)
      naturality_id X := by
        let k' := k.toPseudofunctor
        let x := k'.obj X
        let aX := a.toStrongTrans.app x
        let δ := (k'.mapId X).hom
        change (a.toStrongTrans.naturality (k'.map (𝟙 X))).hom ≫
            aX ◁ (Q.map₂ δ ≫ (Q.mapId x).hom) =
          (P.map₂ δ ≫ (P.mapId x).hom) ▷ aX ≫ (λ_ aX).hom ≫ (ρ_ aX).inv
        simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
        rw [← a.toStrongTrans.naturality_naturality_assoc δ, a.toStrongTrans.naturality_id]
      naturality_comp {X Y Z} f g := by
        let k' := k.toPseudofunctor
        let aX := a.toStrongTrans.app (k'.obj X)
        let aY := a.toStrongTrans.app (k'.obj Y)
        let aZ := a.toStrongTrans.app (k'.obj Z)
        let f' := k'.map f
        let g' := k'.map g
        let δ := (k'.mapComp f g).hom
        change (a.toStrongTrans.naturality (k'.map (f ≫ g))).hom ≫
            aX ◁ (Q.map₂ δ ≫ (Q.mapComp f' g').hom) =
          (P.map₂ δ ≫ (P.mapComp f' g').hom) ▷ aZ ≫
            (α_ (P.map f') (P.map g') aZ).hom ≫
            P.map f' ◁ (a.toStrongTrans.naturality g').hom ≫
            (α_ (P.map f') aY (Q.map g')).inv ≫
            (a.toStrongTrans.naturality f').hom ▷ Q.map g' ≫
            (α_ aX (Q.map f') (Q.map g')).hom
        simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
        rw [← a.toStrongTrans.naturality_naturality_assoc δ, a.toStrongTrans.naturality_comp] }
  braided X := a.braided (k.toPseudofunctor.obj X)
  naturalityMonoidal f := a.naturalityMonoidal (k.toPseudofunctor.map f)

end PicardStackMorphism

end HodgeAtoms.Stack
