module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- Compatibility of the five faces of the diagram between two charts
with the comparison on their scheme coordinates. -/
abbrev bigJFixed_chart_compatible {B : Type*} [Bicategory B] {U V W W' Y X S T : B}
    (k : V ⟶ U) (l : W' ⟶ W) (p : U ⟶ W) (q : V ⟶ W')
    (a : U ⟶ X) (b : V ⟶ Y) (r : W ⟶ S) (t : W' ⟶ T)
    (g : Y ⟶ X) (h : T ⟶ S) (f : X ⟶ S) (j : Y ⟶ T)
    (e : g ≫ f ≅ j ≫ h) (A : p ≫ r ≅ a ≫ f) (C : q ≫ t ≅ b ≫ j)
    (s : k ≫ a ≅ b ≫ g) (z : l ≫ r ≅ t ≫ h) (d : q ≫ l ≅ k ≫ p) : Prop :=
    k ◁ A.hom ≫ ((α_ k a f).inv ≫ s.hom ▷ f ≫ (α_ b g f).hom) ≫
      b ◁ e.hom ≫ ((α_ b j h).inv ≫ C.inv ▷ h ≫ (α_ q t h).hom) ≫ q ◁ z.inv =
      (α_ k p r).inv ≫ d.inv ▷ r ≫ (α_ q l r).hom

end HodgeAtoms.Stack
