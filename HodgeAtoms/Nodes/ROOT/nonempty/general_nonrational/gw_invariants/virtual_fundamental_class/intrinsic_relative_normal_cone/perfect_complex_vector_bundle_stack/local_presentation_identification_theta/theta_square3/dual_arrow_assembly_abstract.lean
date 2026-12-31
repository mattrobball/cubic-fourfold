module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Tactic.CategoryTheory.Reassoc

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Pasting a commuting diagram in an arbitrary category, unsigned version. -/
theorem assembly_zero {A : Type*} [Category* A]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : A}
    (x : X₀ ⟶ X₃) (y : X₃ ⟶ X₄) (z : X₄ ⟶ X₅)
    (w : X₀ ⟶ X₆) (u : X₆ ⟶ X₇) (v : X₇ ⟶ X₅)
    (Tr : X₀ ⟶ X₁) (TD : X₁ ⟶ X₂) (Te' : X₂ ⟶ X₃)
    (Te : X₃ ⟶ X₂) (E' : X₂ ⟶ X₄) (E : X₄ ⟶ X₂)
    (m : X₂ ⟶ X₁₀) (l' : X₁₀ ⟶ X₅)
    (t : X₆ ⟶ X₈) (s : X₇ ⟶ X₉) (D1 : X₉ ⟶ X₁₀)
    (mP : X₁ ⟶ X₈) (pf : X₈ ⟶ X₁₀) (pe : X₁₀ ⟶ X₉) (pk : X₈ ⟶ X₉)
    (hx : x = Tr ≫ TD ≫ Te') (hy : y = Te ≫ E') (hz : z = E ≫ m ≫ l')
    (h1 : Te' ≫ Te = 𝟙 X₂) (h2 : E' ≫ E = 𝟙 X₂)
    (hw : w ≫ t = Tr ≫ mP) (hu : u ≫ s = t ≫ pk)
    (hv : v = s ≫ D1 ≫ l') (hpk : pk = pf ≫ pe)
    (hc : pe ≫ D1 = 𝟙 X₁₀) (hn : mP ≫ pf = TD ≫ m) :
    x ≫ y ≫ z = w ≫ u ≫ v := by
  subst hx hy hz hv hpk
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2,
    reassoc_of% hu, reassoc_of% hw,
    reassoc_of% hc, reassoc_of% hn]

/-- Pasting a commuting diagram in a preadditive category, with the two overall signs
of degree one. -/
theorem assembly_one {A : Type*} [Category* A] [Preadditive A]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : A}
    (x : X₀ ⟶ X₃) (y : X₃ ⟶ X₄) (z : X₄ ⟶ X₅)
    (w : X₀ ⟶ X₆) (u : X₆ ⟶ X₇) (v : X₇ ⟶ X₅)
    (Tr : X₀ ⟶ X₁) (TD : X₁ ⟶ X₂) (Te' : X₂ ⟶ X₃)
    (Te : X₃ ⟶ X₂) (E' : X₂ ⟶ X₄) (E : X₄ ⟶ X₂)
    (m : X₂ ⟶ X₁₀) (l' : X₁₀ ⟶ X₅)
    (t : X₆ ⟶ X₈) (s : X₇ ⟶ X₉) (D1 : X₉ ⟶ X₁₀)
    (mP : X₁ ⟶ X₈) (pf : X₈ ⟶ X₁₀) (pe : X₁₀ ⟶ X₉) (pk : X₈ ⟶ X₉)
    (hx : x = -(Tr ≫ TD ≫ Te')) (hy : y = Te ≫ E') (hz : z = E ≫ m ≫ l')
    (h1 : Te' ≫ Te = 𝟙 X₂) (h2 : E' ≫ E = 𝟙 X₂)
    (hw : w ≫ t = Tr ≫ mP) (hu : u ≫ s = t ≫ pk)
    (hv : v = -(s ≫ D1 ≫ l')) (hpk : pk = pf ≫ pe)
    (hc : pe ≫ D1 = 𝟙 X₁₀) (hn : mP ≫ pf = TD ≫ m) :
    x ≫ y ≫ z = w ≫ u ≫ v := by
  subst hx hy hz hv hpk
  simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg]
  congr 1
  rw [reassoc_of% h1, reassoc_of% h2,
    reassoc_of% hu, reassoc_of% hw,
    reassoc_of% hc, reassoc_of% hn]

end HodgeAtoms.Stack
