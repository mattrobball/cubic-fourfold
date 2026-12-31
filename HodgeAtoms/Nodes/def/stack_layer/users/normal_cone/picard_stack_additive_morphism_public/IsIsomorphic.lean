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

/-- Two additive morphisms represent the same class if they admit an invertible monoidal
modification. -/
def IsIsomorphic (f g : PicardStackMorphism P Q M N S T R R') : Prop :=
  ∃ e : Pseudofunctor.StrongTrans.Modification f.toStrongTrans g.toStrongTrans,
    (∀ X, IsIso (e.app X)) ∧ ∀ X,
    letI := M X; letI := N X; letI := S X; letI := T X
    letI := f.braided X; letI := g.braided X
    NatTrans.IsMonoidal (e.app X).toNatTrans




end PicardStackMorphism

end HodgeAtoms.Stack
