module
public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Adding the identity of a summand to the middle map leaves the
connecting morphism unchanged on the original summand and zero on the new one. -/
theorem bigJFixed_augmented_triangle {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] {E G T M S : C}
    {i : E ⟶ G} {b : G ⟶ T} {c : T ⟶ E⟦(1 : ℤ)⟧}
    (h : Triangle.mk i b c ∈ distTriang C) (j : T ⊞ M ≅ S) :
    Triangle.mk (i ≫ biprod.inl) (biprod.map b (𝟙 M) ≫ j.hom)
      (j.inv ≫ biprod.fst ≫ c) ∈ distTriang C := by
  obtain ⟨Z,g,w,hg⟩ := distinguished_cocone_triangle (i ≫ (biprod.inl : G ⟶ G ⊞ M))
  let o := Triangulated.someOctahedron rfl h (binaryBiproductTriangle_distinguished G M) hg
  have hb : b ≫ o.m₁ = biprod.inl ≫ g := o.comm₁
  have hc : o.m₁ ≫ w = c := o.comm₂
  have hs : g ≫ o.m₃ = biprod.snd := o.comm₃
  have hm : o.m₁ ≫ o.m₃ = 0 := comp_distTriang_mor_zero₁₂ _ o.mem
  have hw : g ≫ w = 0 := comp_distTriang_mor_zero₂₃ _ hg
  let θ : T ⊞ M ⟶ Z := biprod.desc o.m₁ (biprod.inr ≫ g)
  let φ : binaryBiproductTriangle T M ⟶
      Triangle.mk o.m₁ o.m₃ ((0 : M ⟶ G⟦(1 : ℤ)⟧) ≫ b⟦(1 : ℤ)⟧') :=
    { hom₁ := 𝟙 _
      hom₂ := θ
      hom₃ := 𝟙 _
      comm₁ := by simp [θ]
      comm₂ := by
        change biprod.snd ≫ 𝟙 M = θ ≫ o.m₃
        apply biprod.hom_ext' <;> simp [θ, hs, hm]
      comm₃ := by simp }
  have : IsIso θ := isIso₂_of_isIso₁₃ φ (binaryBiproductTriangle_distinguished T M) o.mem
    (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  have hθ : θ ≫ w = biprod.fst ≫ c := by
    apply biprod.hom_ext' <;> simp [θ, hc, hw]
  have hmap : biprod.map b (𝟙 M) ≫ θ = g := by
    apply biprod.hom_ext' <;> simp [θ, hb]
  exact isomorphic_distinguished _ hg _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (j.symm ≪≫ asIso θ) (by simp) (by simp [hmap]) (by simp [hθ]))
end HodgeAtoms.Stack
