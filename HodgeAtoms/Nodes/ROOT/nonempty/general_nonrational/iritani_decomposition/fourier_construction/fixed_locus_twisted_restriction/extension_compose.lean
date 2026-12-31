module

public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Compose two extensions whose boundaries factor through the same
object. For distinguished triangles on `i1 : G1 ⟶ G12` with cone `P2` and
on `i' : G12 ⟶ U'` with cone `E`, whose boundaries are `m2` and `e`
followed by `p1 : X ⟶ G1`, the cone of `i1 ≫ i'` is `P2 ⊞ E` with
boundary `biprod.desc m2 e` followed by `p1`. -/
theorem bigJFixed_extension_compose {G1 G12 P2 U' E X : C} {i1 : G1 ⟶ G12} {v2 : G12 ⟶ P2}
    {i' : G12 ⟶ U'} {v' : U' ⟶ E} (p1 : X ⟶ G1) (m2 : P2 ⟶ X⟦(1 : ℤ)⟧) (e : E ⟶ X⟦(1 : ℤ)⟧)
    (h1 : Triangle.mk i1 v2 (m2 ≫ p1⟦(1 : ℤ)⟧') ∈ distTriang C)
    (h2 : Triangle.mk i' v' (e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧') ∈ distTriang C) :
    ∃ w : U' ⟶ P2 ⊞ E,
      Triangle.mk (i1 ≫ i') w (biprod.desc m2 e ≫ p1⟦(1 : ℤ)⟧') ∈ distTriang C ∧
      w ≫ biprod.snd = v' ∧ i' ≫ w = v2 ≫ biprod.inl := by
  obtain ⟨Z, w, δ, h3⟩ := distinguished_cocone_triangle (i1 ≫ i')
  obtain ⟨m₁, m₃, c1, c2, c3, c4, mem⟩ := Triangulated.someOctahedron rfl h1 h2 h3
  have c1' : v2 ≫ m₁ = i' ≫ w := c1
  have c2' : m₁ ≫ δ = m2 ≫ p1⟦(1 : ℤ)⟧' := c2
  have c3' : w ≫ m₃ = v' := c3
  have c4' : δ ≫ i1⟦(1 : ℤ)⟧' = m₃ ≫ e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧' := c4
  have z12 : i1 ≫ v2 = 0 := comp_distTriang_mor_zero₁₂ _ h1
  have hzero : (e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧') ≫ v2⟦(1 : ℤ)⟧' = 0 := by
    rw [Category.assoc, ← Functor.map_comp, Category.assoc, z12, comp_zero, Functor.map_zero,
      comp_zero]
  have m13 : m₁ ≫ m₃ = 0 := comp_distTriang_mor_zero₁₂ _ mem
  obtain ⟨sec, hsec⟩ : ∃ sec : E ⟶ Z, 𝟙 E = sec ≫ m₃ :=
    Triangle.coyoneda_exact₃ _ mem (𝟙 E) (by rw [Category.id_comp]; exact hzero)
  have hsec' : sec ≫ m₃ = 𝟙 E := hsec.symm
  have e1 : (sec ≫ δ) ≫ i1⟦(1 : ℤ)⟧' = e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧' := by
    rw [Category.assoc, c4', ← Category.assoc, hsec', Category.id_comp]
  have e2 : (e ≫ p1⟦(1 : ℤ)⟧') ≫ i1⟦(1 : ℤ)⟧' = e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧' := by
    rw [Category.assoc, ← Functor.map_comp]
  have hy : (sec ≫ δ - e ≫ p1⟦(1 : ℤ)⟧') ≫ (-i1⟦(1 : ℤ)⟧') = 0 := by
    rw [Preadditive.comp_neg, neg_eq_zero, Preadditive.sub_comp, e1, e2, sub_self]
  obtain ⟨h, hh'⟩ : ∃ h : E ⟶ P2, sec ≫ δ - e ≫ p1⟦(1 : ℤ)⟧' = h ≫ m2 ≫ p1⟦(1 : ℤ)⟧' :=
    Triangle.coyoneda_exact₃ _ (rot_of_distTriang _ h1) (sec ≫ δ - e ≫ p1⟦(1 : ℤ)⟧') hy
  obtain ⟨sec', hdef⟩ : ∃ s' : E ⟶ Z, s' = sec - h ≫ m₁ := ⟨_, rfl⟩
  have s1 : sec' ≫ m₃ = 𝟙 E := by
    rw [hdef, Preadditive.sub_comp, hsec', Category.assoc, m13, comp_zero, sub_zero]
  have s2 : sec' ≫ δ = e ≫ p1⟦(1 : ℤ)⟧' := by
    rw [hdef, Preadditive.sub_comp, Category.assoc, c2', ← hh', sub_sub_cancel]
  have hτ3 : biprod.desc m₁ sec' ≫ m₃ = biprod.snd := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, m13, biprod.inl_snd]
    · rw [biprod.inr_desc_assoc, s1, biprod.inr_snd]
  let φ : binaryBiproductTriangle P2 E ⟶
      Triangle.mk m₁ m₃ ((e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧') ≫ v2⟦(1 : ℤ)⟧') :=
    { hom₁ := 𝟙 _
      hom₂ := biprod.desc m₁ sec'
      hom₃ := 𝟙 _
      comm₁ := by
        change biprod.inl ≫ biprod.desc m₁ sec' = 𝟙 P2 ≫ m₁
        rw [biprod.inl_desc, Category.id_comp]
      comm₂ := by
        change biprod.snd ≫ 𝟙 E = biprod.desc m₁ sec' ≫ m₃
        rw [Category.comp_id, hτ3]
      comm₃ := by
        change (0 : E ⟶ P2⟦(1 : ℤ)⟧) ≫ (𝟙 P2)⟦(1 : ℤ)⟧' =
          𝟙 E ≫ (e ≫ (p1 ≫ i1)⟦(1 : ℤ)⟧') ≫ v2⟦(1 : ℤ)⟧'
        rw [zero_comp, Category.id_comp, hzero] }
  have hτ : IsIso (biprod.desc m₁ sec') :=
    isIso₂_of_isIso₁₃ φ (binaryBiproductTriangle_distinguished P2 E) mem
      (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  have hinl : m₁ ≫ inv (biprod.desc m₁ sec') = biprod.inl := by
    rw [IsIso.comp_inv_eq, biprod.inl_desc]
  refine ⟨w ≫ inv (biprod.desc m₁ sec'), ?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ h3 _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (asIso (biprod.desc m₁ sec')) ?_ ?_ ?_)
    · change (i1 ≫ i') ≫ 𝟙 U' = 𝟙 G1 ≫ i1 ≫ i'
      rw [Category.comp_id, Category.id_comp]
    · change (w ≫ inv (biprod.desc m₁ sec')) ≫ biprod.desc m₁ sec' = 𝟙 U' ≫ w
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    · change (biprod.desc m2 e ≫ p1⟦(1 : ℤ)⟧') ≫ (𝟙 G1)⟦(1 : ℤ)⟧' = biprod.desc m₁ sec' ≫ δ
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, c2']
      · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, s2]
  · rw [Category.assoc, ← hτ3, IsIso.inv_hom_id_assoc, c3']
  · rw [← Category.assoc, ← c1', Category.assoc, hinl]

end HodgeAtoms.Stack
