module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Category.Cat

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe v u

namespace HodgeAtoms

/-- Conjugating a morphism by equalities does not change it, heterogeneously. -/
theorem compareConjHEq {D : Type*} [Category D] {a a' b b' : D} (e : a' = a) (φ : a ⟶ b)
    (e' : b = b') : HEq (eqToHom e ≫ φ ≫ eqToHom e') φ := by
  subst e e'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Strong transformations to category-valued pseudofunctors are determined by their components
and the inverse components of their naturality isomorphisms. -/
theorem compareStrongTransExt {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{v, u}}
    {s t : F ⟶ G}
    (happ : ∀ a, s.app a = t.app a)
    (hnat : ∀ {a b} (f : a ⟶ b) (x : F.obj a),
      HEq ((s.naturality f).inv.toNatTrans.app x) ((t.naturality f).inv.toNatTrans.app x)) :
    s = t := by
  revert happ hnat
  obtain ⟨sa, sn, -, -, -⟩ := s
  obtain ⟨ta, tn, -, -, -⟩ := t
  intro happ hnat
  have h : sa = ta := funext happ
  subst h
  congr 1
  funext a b f
  have hinv : (sn f).inv = (tn f).inv := by
    ext x
    exact eq_of_heq (hnat f x)
  calc sn f = (sn f).symm.symm := rfl
    _ = (tn f).symm.symm := congrArg Iso.symm (Iso.ext (α := (sn f).symm) (β := (tn f).symm) hinv)
    _ = tn f := rfl

end HodgeAtoms
