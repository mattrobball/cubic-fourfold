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


/-- The identity additive morphism. -/
def id : PicardStackMorphism P P M M S S R R where
  toStrongTrans := Pseudofunctor.StrongTrans.id P
  braided X := by
    letI := M X; letI := S X
    exact (inferInstance : (𝟭 (P.obj X)).Braided)
  naturalityMonoidal {X Y} f := by
    letI := M X; letI := M Y; letI := S X; letI := S Y
    letI := R f
    let F := (P.map f).toFunctor
    exact (inferInstance : NatTrans.IsMonoidal
      (F.rightUnitor.hom ≫ F.leftUnitor.inv))



end PicardStackMorphism

end HodgeAtoms.Stack
