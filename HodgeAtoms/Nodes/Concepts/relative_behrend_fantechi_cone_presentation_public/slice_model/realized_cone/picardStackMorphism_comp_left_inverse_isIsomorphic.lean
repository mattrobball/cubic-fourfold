module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

public section

set_option linter.style.haveILetI false

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans CategoryTheory.Bicategory

namespace HodgeAtoms.Stack

universe u v u' v'

variable {B : Type u} [Category.{v} B]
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

/-- If an additive morphism `a` has left inverse `g` up to isomorphism, then `a` composed
with `g` composed with any `b` is isomorphic to `b`. -/
theorem picardStackMorphism_comp_left_inverse_isIsomorphic
    (a : PicardStackMorphism P Q M N S T R R')
    (g : PicardStackMorphism Q P N M T S R' R)
    (b : PicardStackMorphism P L M O S U R R'')
    (h : (a.comp g).IsIsomorphic
      (PicardStackMorphism.id (P := P) (M := M) (S := S) (R := R))) :
    (a.comp (g.comp b)).IsIsomorphic b := by
  have h1 : ((a.comp g).comp b).IsIsomorphic (a.comp (g.comp b)) :=
    PicardStackMorphism.comp_assoc_isIsomorphic a g b
  have h2 : ((a.comp g).comp b).IsIsomorphic (PicardStackMorphism.id.comp b) :=
    PicardStackMorphism.IsIsomorphic.comp h
      (PicardStackMorphism.IsIsomorphic.refl b)
  have h3 : (PicardStackMorphism.id.comp b).IsIsomorphic b :=
    PicardStackMorphism.id_comp_isIsomorphic b
  exact (PicardStackMorphism.IsIsomorphic.symm h1).trans (h2.trans h3)

end HodgeAtoms.Stack
