module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Add a spectator summand to the second and third terms of a
distinguished triangle. -/
theorem bigJFixed_triangle_summand {K P V : C} {f : K ⟶ P} {r : P ⟶ V}
    {δ : V ⟶ K⟦(1 : ℤ)⟧} (h : Triangle.mk f r δ ∈ distTriang C) (E : C) :
    Triangle.mk (f ≫ biprod.inl) (biprod.map r (𝟙 E)) (biprod.fst ≫ δ) ∈ distTriang C := by
  obtain ⟨Z, g, hh, h3⟩ := distinguished_cocone_triangle (f ≫ (biprod.inl : P ⟶ P ⊞ E))
  have hb : Triangle.mk (biprod.inl : P ⟶ P ⊞ E) biprod.snd (0 : E ⟶ P⟦(1 : ℤ)⟧) ∈
      distTriang C := binaryBiproductTriangle_distinguished P E
  obtain ⟨m₁, m₃, c1, c2, c3, -, mem⟩ := Triangulated.someOctahedron rfl h hb h3
  have c1' : r ≫ m₁ = biprod.inl ≫ g := c1
  have c2' : m₁ ≫ hh = δ := c2
  have c3' : g ≫ m₃ = biprod.snd := c3
  have gh : g ≫ hh = 0 := comp_distTriang_mor_zero₂₃ _ h3
  have m13 : m₁ ≫ m₃ = 0 := comp_distTriang_mor_zero₁₂ _ mem
  have s1 : (biprod.inr ≫ g) ≫ m₃ = 𝟙 E := by rw [Category.assoc, c3', biprod.inr_snd]
  have hτ3 : biprod.desc m₁ (biprod.inr ≫ g) ≫ m₃ = biprod.snd := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, m13, biprod.inl_snd]
    · rw [biprod.inr_desc_assoc, s1, biprod.inr_snd]
  let φ : binaryBiproductTriangle V E ⟶
      Triangle.mk m₁ m₃ ((0 : E ⟶ P⟦(1 : ℤ)⟧) ≫ r⟦(1 : ℤ)⟧') :=
    { hom₁ := 𝟙 _
      hom₂ := biprod.desc m₁ (biprod.inr ≫ g)
      hom₃ := 𝟙 _
      comm₁ := by
        change biprod.inl ≫ biprod.desc m₁ (biprod.inr ≫ g) = 𝟙 V ≫ m₁
        rw [biprod.inl_desc, Category.id_comp]
      comm₂ := by
        change biprod.snd ≫ 𝟙 E = biprod.desc m₁ (biprod.inr ≫ g) ≫ m₃
        rw [Category.comp_id, hτ3]
      comm₃ := by
        change (0 : E ⟶ V⟦(1 : ℤ)⟧) ≫ (𝟙 V)⟦(1 : ℤ)⟧' =
          𝟙 E ≫ (0 : E ⟶ P⟦(1 : ℤ)⟧) ≫ r⟦(1 : ℤ)⟧'
        rw [zero_comp, zero_comp, comp_zero] }
  have hτ : IsIso (biprod.desc m₁ (biprod.inr ≫ g)) :=
    isIso₂_of_isIso₁₃ φ (binaryBiproductTriangle_distinguished V E) mem
      (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  refine isomorphic_distinguished _ h3 _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso (biprod.desc m₁ (biprod.inr ≫ g))) ?_ ?_ ?_)
  · change (f ≫ biprod.inl) ≫ 𝟙 (P ⊞ E) = 𝟙 K ≫ f ≫ biprod.inl
    rw [Category.comp_id, Category.id_comp]
  · change biprod.map r (𝟙 E) ≫ biprod.desc m₁ (biprod.inr ≫ g) = 𝟙 (P ⊞ E) ≫ g
    rw [Category.id_comp]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, c1']
    · rw [biprod.inr_map_assoc, Category.id_comp, biprod.inr_desc]
  · change (biprod.fst ≫ δ) ≫ (𝟙 K)⟦(1 : ℤ)⟧' = biprod.desc m₁ (biprod.inr ≫ g) ≫ hh
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    apply biprod.hom_ext'
    · rw [biprod.inl_fst_assoc, biprod.inl_desc_assoc, c2']
    · rw [biprod.inr_fst_assoc, zero_comp, biprod.inr_desc_assoc, Category.assoc, gh, comp_zero]

end HodgeAtoms.Stack
