module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory

namespace HodgeAtoms

universe v₁ v₂ u₁ u₂

/-- Two transported maps agree after precomposition with `φ` when the comparison isomorphisms
of their two retractions satisfy the associativity, whiskering and pasting identities at the
source of `φ`. All comparisons are arbitrary maps in the two categories. -/
@[blueprint "whiskered_section_comp_eq"]
theorem whiskeredSection_comp_eq
    {W : Type u₁} [Category.{v₁} W] {D : Type u₂} [Category.{v₂} D]
    (Ed : D ⥤ W) {E₁ E₂ : W ⥤ D} {G₁ G₂ I : W ⥤ W}
    (u : I ≅ 𝟭 W) (a₁ : G₁ ≅ I) (a₂ : G₂ ≅ I)
    (d₁ : G₁ ⟶ E₁ ⋙ Ed) (d₂ : G₂ ⟶ E₂ ⋙ Ed)
    {X Y : W} (φ : X ⟶ Y) {Z : D} (f₁ : E₁.obj Y ⟶ Z) (f₂ : E₂.obj Y ⟶ Z)
    {C₁ C₂ : D} (c₁ : C₁ ⟶ E₁.obj X) (c₂ : C₂ ⟶ E₂.obj X) (b : C₁ ⟶ C₂) (_ : IsIso c₁)
    (hb : b ≫ c₂ ≫ E₂.map φ ≫ f₂ = c₁ ≫ E₁.map φ ≫ f₁)
    {L₁ L₂ M₁ M₂ N : W} (t₁ : L₁ ⟶ M₁) (t₂ : L₂ ⟶ M₂)
    (m₁ : M₁ ⟶ G₁.obj X) (m₂ : M₂ ⟶ G₂.obj X) (_ : IsIso t₁) (_ : IsIso m₁)
    (l₁ : L₁ ⟶ Ed.obj C₁) (l₂ : L₂ ⟶ Ed.obj C₂)
    (w₁ : M₁ ⟶ N) (w₂ : M₂ ⟶ N) (n : N ⟶ I.obj X) (z : L₁ ⟶ L₂)
    (ht₁ : t₁ ≫ m₁ ≫ d₁.app X = l₁ ≫ Ed.map c₁)
    (ht₂ : t₂ ≫ m₂ ≫ d₂.app X = l₂ ≫ Ed.map c₂)
    (hw₁ : w₁ ≫ n = m₁ ≫ a₁.hom.app X) (hw₂ : w₂ ≫ n = m₂ ≫ a₂.hom.app X)
    (hz : z ≫ l₂ = l₁ ≫ Ed.map b)
    (hc : t₁ ≫ w₁ = z ≫ t₂ ≫ w₂) :
    φ ≫ u.inv.app Y ≫ a₁.inv.app Y ≫ d₁.app Y ≫ Ed.map f₁ =
      φ ≫ u.inv.app Y ≫ a₂.inv.app Y ≫ d₂.app Y ≫ Ed.map f₂ := by
  have nat₁ : φ ≫ u.inv.app Y ≫ a₁.inv.app Y ≫ d₁.app Y =
      u.inv.app X ≫ a₁.inv.app X ≫ d₁.app X ≫ Ed.map (E₁.map φ) := by
    have h := (u.inv ≫ a₁.inv ≫ d₁).naturality φ
    simpa using h
  have nat₂ : φ ≫ u.inv.app Y ≫ a₂.inv.app Y ≫ d₂.app Y =
      u.inv.app X ≫ a₂.inv.app X ≫ d₂.app X ≫ Ed.map (E₂.map φ) := by
    have h := (u.inv ≫ a₂.inv ≫ d₂).naturality φ
    simpa using h
  have hpre : t₁ ≫ m₁ ≫ a₁.hom.app X = z ≫ t₂ ≫ m₂ ≫ a₂.hom.app X := by
    rw [← hw₁, ← hw₂, ← Category.assoc, hc]
    simp only [Category.assoc]
  have key : a₁.inv.app X ≫ d₁.app X ≫ Ed.map (E₁.map φ) ≫ Ed.map f₁ =
      a₂.inv.app X ≫ d₂.app X ≫ Ed.map (E₂.map φ) ≫ Ed.map f₂ := by
    rw [← cancel_epi (t₁ ≫ m₁ ≫ a₁.hom.app X)]
    have left : (t₁ ≫ m₁ ≫ a₁.hom.app X) ≫ a₁.inv.app X ≫ d₁.app X ≫
        Ed.map (E₁.map φ) ≫ Ed.map f₁ = z ≫ l₂ ≫ Ed.map (c₂ ≫ E₂.map φ ≫ f₂) := by
      calc (t₁ ≫ m₁ ≫ a₁.hom.app X) ≫ a₁.inv.app X ≫ d₁.app X ≫
            Ed.map (E₁.map φ) ≫ Ed.map f₁
          = (t₁ ≫ m₁ ≫ d₁.app X) ≫ Ed.map (E₁.map φ) ≫ Ed.map f₁ := by simp
        _ = l₁ ≫ Ed.map (c₁ ≫ E₁.map φ ≫ f₁) := by rw [ht₁]; simp
        _ = (l₁ ≫ Ed.map b) ≫ Ed.map (c₂ ≫ E₂.map φ ≫ f₂) := by rw [← hb]; simp
        _ = z ≫ l₂ ≫ Ed.map (c₂ ≫ E₂.map φ ≫ f₂) := by rw [← hz, Category.assoc]
    have right : (t₁ ≫ m₁ ≫ a₁.hom.app X) ≫ a₂.inv.app X ≫ d₂.app X ≫
        Ed.map (E₂.map φ) ≫ Ed.map f₂ = z ≫ l₂ ≫ Ed.map (c₂ ≫ E₂.map φ ≫ f₂) := by
      rw [hpre]
      calc (z ≫ t₂ ≫ m₂ ≫ a₂.hom.app X) ≫ a₂.inv.app X ≫ d₂.app X ≫
            Ed.map (E₂.map φ) ≫ Ed.map f₂
          = z ≫ (t₂ ≫ m₂ ≫ d₂.app X) ≫ Ed.map (E₂.map φ) ≫ Ed.map f₂ := by simp
        _ = z ≫ l₂ ≫ Ed.map (c₂ ≫ E₂.map φ ≫ f₂) := by rw [ht₂]; simp
    exact left.trans right.symm
  calc φ ≫ u.inv.app Y ≫ a₁.inv.app Y ≫ d₁.app Y ≫ Ed.map f₁
      = (φ ≫ u.inv.app Y ≫ a₁.inv.app Y ≫ d₁.app Y) ≫ Ed.map f₁ := by
        simp only [Category.assoc]
    _ = u.inv.app X ≫ a₁.inv.app X ≫ d₁.app X ≫ Ed.map (E₁.map φ) ≫ Ed.map f₁ := by
        rw [nat₁]; simp only [Category.assoc]
    _ = u.inv.app X ≫ a₂.inv.app X ≫ d₂.app X ≫ Ed.map (E₂.map φ) ≫ Ed.map f₂ := by
        rw [key]
    _ = (φ ≫ u.inv.app Y ≫ a₂.inv.app Y ≫ d₂.app Y) ≫ Ed.map f₂ := by
        rw [nat₂]; simp only [Category.assoc]
    _ = φ ≫ u.inv.app Y ≫ a₂.inv.app Y ≫ d₂.app Y ≫ Ed.map f₂ := by
        simp only [Category.assoc]

end HodgeAtoms
