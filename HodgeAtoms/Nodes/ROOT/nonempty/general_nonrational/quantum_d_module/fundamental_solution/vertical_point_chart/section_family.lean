module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Equivalence

/-!
# Objects with a section of their total space

Let `Φ` send the objects of a category `M` over `S` to presheaves on `S` over the presheaf of the
base object. A functor `P : U ⥤ M` presents the pairs of an object and a section of its total
space if each object of `U` carries a section, arrows of `U` are the arrows of `M` respecting the
sections, and every section of every restriction arises.
-/

public section
open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack

variable {S : Type u} [Category.{v} S] {M U M₀ U₀ : Type*} [Category* M] [Category* U]
  [Category* M₀] [Category* U₀]

/-- A functor `P : U ⥤ M` which presents the objects of `M` with a section of the presheaf `Φ`. -/
structure SectionFamily (P : U ⥤ M) (b : M ⥤ S) (Φ : M ⥤ Sᵒᵖ ⥤ Type v)
    (p : Φ ⟶ b ⋙ yoneda) where
  /-- The section carried by an object of `U`. -/
  sec : ∀ v : U, yoneda.obj (b.obj (P.obj v)) ⟶ Φ.obj (P.obj v)
  /-- It is a section of the structure map. -/
  over : ∀ v, sec v ≫ p.app (P.obj v) = 𝟙 _
  /-- Arrows of `U` respect the sections. -/
  nat : ∀ {v v' : U} (a : v ⟶ v'),
    sec v ≫ Φ.map (P.map a) = yoneda.map (b.map (P.map a)) ≫ sec v'
  /-- An arrow of `M` respecting the sections comes from exactly one arrow of `U`. -/
  lift : ∀ {v v' : U} (t : P.obj v ⟶ P.obj v'),
    sec v ≫ Φ.map t = yoneda.map (b.map t) ≫ sec v' → ∃! a : v ⟶ v', P.map a = t
  /-- Every section of a restriction of an object of `M` arises from `U`. -/
  exist : ∀ (z : M) {T : S} (q : yoneda.obj T ⟶ Φ.obj z),
    ∃ (v : U) (e : T ≅ b.obj (P.obj v)) (c : P.obj v ⟶ z),
      yoneda.map e.hom ≫ sec v ≫ Φ.map c = q

end HodgeAtoms.Stack
