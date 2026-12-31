module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cone_difference

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

/-- Change the first object of a distinguished triangle along an isomorphism. -/
theorem exists_triangle_of_iso_comp {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {A A' L M : T} (s : A' ⟶ A) [IsIso s] {f : A' ⟶ L} {g : A ⟶ L} (h : s ≫ g = f) {m : L ⟶ M}
    {r : M ⟶ A'⟦(1 : ℤ)⟧} (hT : Triangle.mk f m r ∈ distTriang T) :
    ∃ r', Triangle.mk g m r' ∈ distTriang T := by
  refine ⟨r ≫ s⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (asIso s).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · simp [← h]
  · simp
  · simp

/-- **Pulling back the cone of two maps.** Let `Φ` be a triangulated functor, let `E₁` be the cone of
`σ₁` and `C` the cone of `σ₂` followed by `E ⟶ E₁`. Suppose `Φ(σ₁)` and `Φ(σ₂)` are maps `ω₁, ω₂` from one
object, up to isomorphisms of their sources. Then `Φ(C)` is obtained from the cone `G` of `ω₁ - ω₂` as the
cone of `ω₂` followed by `Φ(E) ⟶ G`. -/
theorem nonempty_iso_map_cone_of_difference {T T' : Type*} [Category* T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    [Category* T'] [Preadditive T'] [HasZeroObject T'] [HasShift T' ℤ]
    [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T'] [IsTriangulated T']
    (Φ : T ⥤ T') [Φ.CommShift ℤ] [Φ.IsTriangulated]
    {Ω₁ Ω₂ E E₁ C : T} {σ₁ : Ω₁ ⟶ E} {σ₂ : Ω₂ ⟶ E} {x₁ : E ⟶ E₁} {w₁ : E₁ ⟶ Ω₁⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk σ₁ x₁ w₁ ∈ distTriang T) {x₂ : E₁ ⟶ C} {w₂ : C ⟶ Ω₂⟦(1 : ℤ)⟧}
    (hT₂ : Triangle.mk (σ₂ ≫ x₁) x₂ w₂ ∈ distTriang T)
    {Ω G F : T'} (s₁ : Φ.obj Ω₁ ⟶ Ω) [IsIso s₁] (s₂ : Φ.obj Ω₂ ⟶ Ω) [IsIso s₂]
    {ω₁ ω₂ : Ω ⟶ Φ.obj E} (h₁ : s₁ ≫ ω₁ = Φ.map σ₁) (h₂ : s₂ ≫ ω₂ = Φ.map σ₂)
    {j : Φ.obj E ⟶ G} {δ : G ⟶ Ω⟦(1 : ℤ)⟧} (hG : Triangle.mk (ω₁ - ω₂) j δ ∈ distTriang T')
    {x : G ⟶ F} {w : F ⟶ Ω⟦(1 : ℤ)⟧} (hF : Triangle.mk (ω₂ ≫ j) x w ∈ distTriang T') :
    Nonempty (Φ.obj C ≅ F) := by
  obtain ⟨r₁, k₁⟩ := exists_triangle_of_iso_comp s₁ h₁ (Φ.map_distinguished _ hT₁)
  have h₂' : s₂ ≫ ω₂ ≫ Φ.map x₁ = Φ.map (σ₂ ≫ x₁) := by
    rw [Φ.map_comp, ← h₂, Category.assoc]
  obtain ⟨r₂, k₂⟩ := exists_triangle_of_iso_comp s₂ h₂' (Φ.map_distinguished _ hT₂)
  exact nonempty_iso_cone_of_difference ω₁ ω₂ k₁ k₂ hG hF

end HodgeAtoms
