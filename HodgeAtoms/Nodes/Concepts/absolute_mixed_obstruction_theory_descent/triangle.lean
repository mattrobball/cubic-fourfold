module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C]

/-- Transport a triangle of backwards arrows across six vertex identifications.
The three changes between repeated vertices are allowed to be nontrivial. -/
theorem atlasTriangleTransport
    {x₀ x₁ x₂ y₀ y₁ y₂ u₀ u₁ u₂ v₀ v₁ v₂ : C}
    {i : x₁ ⟶ x₀} {j : x₂ ⟶ y₁} {k : y₂ ⟶ y₀}
    {a : x₀ ⟶ y₀} {b : x₁ ⟶ y₁} {c : x₂ ⟶ y₂}
    {I : u₁ ⟶ u₀} {J : u₂ ⟶ v₁} {K : v₂ ⟶ v₀}
    {A : u₀ ⟶ v₀} {B : u₁ ⟶ v₁} {C' : u₂ ⟶ v₂}
    (s₀ : u₀ ⟶ x₀) (s₁ : u₁ ⟶ x₁) (s₂ : u₂ ⟶ x₂)
    (t₀ : v₀ ⟶ y₀) (t₁ : v₁ ⟶ y₁) (t₂ : v₂ ⟶ y₂)
    [IsIso b] [IsIso B] [Mono t₀]
    (tri : c ≫ k = j ≫ inv b ≫ i ≫ a)
    (hi : s₁ ≫ i = I ≫ s₀) (hj : s₂ ≫ j = J ≫ t₁) (hk : t₂ ≫ k = K ≫ t₀)
    (ha : s₀ ≫ a = A ≫ t₀) (hb : s₁ ≫ b = B ≫ t₁) (hc : s₂ ≫ c = C' ≫ t₂) :
    C' ≫ K = J ≫ inv B ≫ I ≫ A := by
  apply (cancel_mono t₀).mp
  have h : t₁ ≫ inv b = inv B ≫ s₁ := by
    apply (cancel_epi B).mp
    rw [← Category.assoc, ← hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [← hk, ← Category.assoc, ← hc, Category.assoc, tri, ← Category.assoc s₂, hj,
    Category.assoc, ← Category.assoc t₁, h, Category.assoc, ← Category.assoc s₁, hi,
    Category.assoc, ha]

/-- Three commuting edge squares between two triangles determine the final
vertex comparison from the initial and middle comparisons. -/
theorem atlasTripleCancellation
    {x₀ x₁ x₂ y₀ y₁ y₂ u₀ u₁ u₂ v₀ v₁ v₂ : C}
    {i : x₁ ⟶ x₀} {j : x₂ ⟶ y₁} {k : y₂ ⟶ y₀}
    {a : x₀ ⟶ y₀} {b : x₁ ⟶ y₁} {c : x₂ ⟶ y₂}
    {I : u₁ ⟶ u₀} {J : u₂ ⟶ v₁} {K : v₂ ⟶ v₀}
    {A : u₀ ⟶ v₀} {B : u₁ ⟶ v₁} {C' : u₂ ⟶ v₂}
    (s₀ : u₀ ⟶ x₀) (s₁ : u₁ ⟶ x₁) (s₂ : u₂ ⟶ x₂)
    (t₀ : v₀ ⟶ y₀) (t₁ : v₁ ⟶ y₁) (t₂ : v₂ ⟶ y₂)
    [IsIso b] [IsIso B] [Mono k]
    (tri : c ≫ k = j ≫ inv b ≫ i ≫ a)
    (tri' : C' ≫ K = J ≫ inv B ≫ I ≫ A)
    (hi : s₁ ≫ i = I ≫ s₀) (hj : s₂ ≫ j = J ≫ t₁) (hk : t₂ ≫ k = K ≫ t₀)
    (ha : s₀ ≫ a = A ≫ t₀) (hb : s₁ ≫ b = B ≫ t₁) :
    s₂ ≫ c = C' ≫ t₂ := by
  apply (cancel_mono k).mp
  have h : t₁ ≫ inv b = inv B ≫ s₁ := by
    apply (cancel_epi B).mp
    rw [← Category.assoc, ← hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [tri, hk, ← Category.assoc C', tri', ← Category.assoc s₂, hj, Category.assoc,
    ← Category.assoc t₁, h, Category.assoc, ← Category.assoc s₁, hi, Category.assoc, ha]
  simp only [Category.assoc]

end HodgeAtoms.Stack
