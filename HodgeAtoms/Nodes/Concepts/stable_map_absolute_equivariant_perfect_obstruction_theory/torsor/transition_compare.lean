module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Category.Basic
public section
open CategoryTheory
namespace HodgeAtoms

/-- Compare the product with the composite after transport to the common category. -/
theorem transitionPairCompare {D : Type*} [Category* D]
    {A B U V W Y v w y : D}
    {k : y ⟶ w} {x : B ⟶ A} {z : V ⟶ U} {l : Y ⟶ W}
    {q : v ⟶ V} {s : w ⟶ W} {t : y ⟶ Y}
    {e : v ⟶ y} {α : W ⟶ A} {β : U ⟶ B} {γ : Y ⟶ V}
    (hk : k ≫ s = t ≫ l)
    (hq : q = e ≫ t ≫ γ)
    (hc : l ≫ α = γ ≫ z ≫ β ≫ x) :
    q ≫ z ≫ β ≫ x = e ≫ k ≫ s ≫ α := by
  rw [hq, ← Category.assoc k, hk]
  simp only [Category.assoc, hc]
end HodgeAtoms
