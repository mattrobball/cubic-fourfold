module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v

/-- The universal arrow between two augmented extensions respects the
augmentations. Maps from the two extensions which agree on both inputs to
the pushout agree after composing with this arrow. -/
theorem markedLift_pushout_map {C : Type u} [Category.{v} C]
    {R D A E B H : C} {i : R ⟶ D} {a : R ⟶ A} {j : A ⟶ E} {g : D ⟶ E}
    {b : R ⟶ B} {k : B ⟶ H} {h : D ⟶ H}
    (sq : IsPushout a i j g) (sq' : b ≫ k = i ≫ h)
    (d : D ⟶ R) (e : E ⟶ A) (l : H ⟶ B)
    (hj : j ≫ e = 𝟙 _) (hk : k ≫ l = 𝟙 _) (hg : g ≫ e = d ≫ a) (hh : h ≫ l = d ≫ b)
    (u : A ⟶ B) (hu : a ≫ u = b) :
    ∃ m : E ⟶ H, j ≫ m = u ≫ k ∧ g ≫ m = h ∧ m ≫ l = e ≫ u ∧
      ∀ {Z : C} (p : E ⟶ Z) (q : H ⟶ Z),
        j ≫ p = u ≫ k ≫ q → g ≫ p = h ≫ q → p = m ≫ q := by
  have hc : a ≫ u ≫ k = i ≫ h := by rw [← Category.assoc, hu, sq']
  let m := sq.desc (u ≫ k) h hc
  have h₁ : j ≫ m = u ≫ k := sq.inl_desc _ _ _
  have h₂ : g ≫ m = h := sq.inr_desc _ _ _
  refine ⟨m, h₁, h₂, sq.hom_ext ?_ ?_, ?_⟩
  · rw [← Category.assoc, h₁, Category.assoc, hk, ← Category.assoc j, hj,
      Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, h₂, hh, ← Category.assoc g, hg, Category.assoc, hu]
  · intro Z p q hp hq
    apply sq.hom_ext
    · rw [← Category.assoc j m, h₁, Category.assoc, hp]
    · rw [← Category.assoc g m, h₂, hq]

end HodgeAtoms.Stack
