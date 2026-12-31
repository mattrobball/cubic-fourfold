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



/-- Vertical composition of additive morphisms.
Given two additive morphisms `a : PicardStackMorphism P Q` and `b : PicardStackMorphism Q L`,
the composition `a.comp b` is an additive morphism `PicardStackMorphism P L`
obtained by composing their underlying strong transformations and lifting the monoidal structure
and braided properties accordingly. -/
def comp (a : PicardStackMorphism P Q M N S T R R')
    (b : PicardStackMorphism Q L N O T U R' R'') :
    PicardStackMorphism P L M O S U R R'' where
  toStrongTrans := a.toStrongTrans.vcomp b.toStrongTrans
  braided X := by
    letI := M X; letI := N X; letI := O X; letI := S X; letI := T X; letI := U X
    letI := a.braided X; letI := b.braided X
    exact (inferInstance : ((a.toStrongTrans.app X).toFunctor ⋙
      (b.toStrongTrans.app X).toFunctor).Braided)
  naturalityMonoidal {X Y} f := by
    letI := M X; letI := M Y; letI := N X; letI := N Y; letI := O X; letI := O Y
    letI := S X; letI := S Y; letI := T X; letI := T Y; letI := U X; letI := U Y
    letI := R f; letI := R' f; letI := R'' f
    letI := a.braided X; letI := a.braided Y; letI := b.braided X; letI := b.braided Y
    let p := (P.map f).toFunctor
    let q := (Q.map f).toFunctor
    let l := (L.map f).toFunctor
    let aX := (a.toStrongTrans.app X).toFunctor
    let aY := (a.toStrongTrans.app Y).toFunctor
    let bX := (b.toStrongTrans.app X).toFunctor
    let bY := (b.toStrongTrans.app Y).toFunctor
    letI : p.Monoidal := R f
    letI : q.Monoidal := R' f
    letI : l.Monoidal := R'' f
    letI : aX.Braided := a.braided X
    letI : aY.Braided := a.braided Y
    letI : bX.Braided := b.braided X
    letI : bY.Braided := b.braided Y
    let α : p ⋙ aY ⟶ aX ⋙ q := (a.toStrongTrans.naturality f).hom.toNatTrans
    let β : q ⋙ bY ⟶ bX ⋙ l := (b.toStrongTrans.naturality f).hom.toNatTrans
    haveI : NatTrans.IsMonoidal α := a.naturalityMonoidal f
    haveI : NatTrans.IsMonoidal β := b.naturalityMonoidal f
    change NatTrans.IsMonoidal
      ((Functor.associator p aY bY).inv ≫ Functor.whiskerRight α bY ≫
        (Functor.associator aX q bY).hom ≫ Functor.whiskerLeft aX β ≫
        (Functor.associator aX bX l).inv)
    apply NatTrans.IsMonoidal.comp


end PicardStackMorphism

end HodgeAtoms.Stack
