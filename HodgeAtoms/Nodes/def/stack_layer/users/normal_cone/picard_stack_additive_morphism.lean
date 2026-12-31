module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section

set_option linter.style.haveILetI false

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v u' v'

variable {B : Type u} [Category.{v} B]

/-- An additive morphism between pseudofunctors with symmetric monoidal fibres. -/
@[blueprint "picard_stack_additive_morphism"]
structure PicardStackMorphism (P Q : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'})
    (M : ∀ X, MonoidalCategory (P.obj X)) (N : ∀ X, MonoidalCategory (Q.obj X))
    (S : ∀ X, letI := M X; SymmetricCategory (P.obj X))
    (T : ∀ X, letI := N X; SymmetricCategory (Q.obj X))
    (R : ∀ {X Y} (f : X ⟶ Y), letI := M X; letI := M Y; (P.map f).toFunctor.Monoidal)
    (R' : ∀ {X Y} (f : X ⟶ Y), letI := N X; letI := N Y; (Q.map f).toFunctor.Monoidal) where
  toStrongTrans : Pseudofunctor.StrongTrans P Q
  braided (X) : letI := M X; letI := N X; letI := S X; letI := T X
    (toStrongTrans.app X).toFunctor.Braided
  naturalityMonoidal {X Y} (f : X ⟶ Y) :
    letI := M X; letI := M Y; letI := N X; letI := N Y
    letI := S X; letI := S Y; letI := T X; letI := T Y
    letI := R f; letI := R' f
    letI := braided X; letI := braided Y
    NatTrans.IsMonoidal
      (show (P.map f).toFunctor ⋙ (toStrongTrans.app Y).toFunctor ⟶
          (toStrongTrans.app X).toFunctor ⋙ (Q.map f).toFunctor
        from (toStrongTrans.naturality f).hom.toNatTrans)

namespace PicardStackMorphism






end PicardStackMorphism

end HodgeAtoms.Stack
