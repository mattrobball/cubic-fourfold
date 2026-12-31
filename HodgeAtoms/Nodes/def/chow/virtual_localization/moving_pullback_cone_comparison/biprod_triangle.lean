module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The inclusion of the second summand and the projection to the first one form a distinguished
triangle. -/
theorem biprod_inr_fst_distinguished (X K : C) :
    Triangle.mk (biprod.inr : K ⟶ X ⊞ K) biprod.fst (0 : X ⟶ K⟦(1 : ℤ)⟧) ∈ distTriang C :=
  isomorphic_distinguished _ (binaryBiproductTriangle_distinguished K X) _
    (Triangle.isoMk _ _ (Iso.refl _) (biprod.braiding X K) (Iso.refl _)
      (by
        change biprod.inr ≫ (biprod.braiding X K).hom = 𝟙 K ≫ biprod.inl
        apply biprod.hom_ext <;> simp)
      (by simp) (by simp))

/-- If `P ⟶ K ⟶ Q` is part of a distinguished triangle, then so is `P ⟶ X ⊞ K ⟶ X ⊞ Q`. -/
theorem exists_distinguished_biprod_map [IsTriangulated C] (X : C) {P K Q : C} {u : P ⟶ K}
    {v : K ⟶ Q} {d : Q ⟶ P⟦(1 : ℤ)⟧} (h : Triangle.mk u v d ∈ distTriang C) :
    ∃ δ : X ⊞ Q ⟶ P⟦(1 : ℤ)⟧,
      Triangle.mk (u ≫ biprod.inr) (biprod.map (𝟙 X) v) δ ∈ distTriang C := by
  obtain ⟨Z, g, w, hg⟩ := distinguished_cocone_triangle (u ≫ (biprod.inr : K ⟶ X ⊞ K))
  let o := Triangulated.someOctahedron rfl h (biprod_inr_fst_distinguished X K) hg
  have c₁ : v ≫ o.m₁ = biprod.inr ≫ g := o.comm₁
  have c₃ : g ≫ o.m₃ = biprod.fst := o.comm₃
  let θ : X ⊞ Q ⟶ Z := biprod.desc (biprod.inl ≫ g) o.m₁
  have hm : o.m₁ ≫ o.m₃ = 0 := comp_distTriang_mor_zero₁₂ _ o.mem
  let φ : Triangle.mk (biprod.inr : Q ⟶ X ⊞ Q) biprod.fst (0 : X ⟶ Q⟦(1 : ℤ)⟧) ⟶
      Triangle.mk o.m₁ o.m₃ ((0 : X ⟶ K⟦(1 : ℤ)⟧) ≫ v⟦(1 : ℤ)⟧') :=
    { hom₁ := 𝟙 _
      hom₂ := θ
      hom₃ := 𝟙 _
      comm₁ := by simp [θ]
      comm₂ := by
        change biprod.fst ≫ 𝟙 X = θ ≫ o.m₃
        apply biprod.hom_ext' <;> simp [θ, c₃, hm]
      comm₃ := by simp }
  have : IsIso θ := isIso₂_of_isIso₁₃ φ (biprod_inr_fst_distinguished X Q) o.mem
    (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  refine ⟨θ ≫ w, isomorphic_distinguished _ hg _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso θ) (by simp) ?_ (by simp))⟩
  change biprod.map (𝟙 X) v ≫ θ = 𝟙 _ ≫ g
  apply biprod.hom_ext' <;> simp [θ, c₁]

/-- Let `P ⟶ K ⟶ Q` be part of a distinguished triangle, let `Y` be isomorphic to `X ⊞ K` and `R` to
`X ⊞ Q`. Then the induced maps `P ⟶ Y ⟶ R` are part of a distinguished triangle. -/
theorem exists_distinguished_of_biprod_iso [IsTriangulated C] {X P K Q Y R : C} {u : P ⟶ K}
    {v : K ⟶ Q} {d : Q ⟶ P⟦(1 : ℤ)⟧} (h : Triangle.mk u v d ∈ distTriang C)
    (σ : X ⊞ K ≅ Y) (α : R ≅ X ⊞ Q) :
    ∃ δ : R ⟶ P⟦(1 : ℤ)⟧,
      Triangle.mk (u ≫ biprod.inr ≫ σ.hom) (σ.inv ≫ biprod.map (𝟙 X) v ≫ α.inv) δ ∈
        distTriang C := by
  obtain ⟨δ, hδ⟩ := exists_distinguished_biprod_map X h
  exact ⟨α.hom ≫ δ, isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (Iso.refl _) σ.symm α (by simp) (by simp) (by simp))⟩

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Let `L i ⟶ M i` and `Y ⟶ M i` be families of maps. If the map from `Y ≅ X ⊞ K` to `M i` is
`m ≫ t i` on `X` and zero on `K`, and `j = i`, then the map from `Y` to `M j` is the composite of
the induced map `Y ⟶ R ≅ X ⊞ Q`, the map from `R` that is `m` on `X` and zero on `Q`, and `t j`. -/
theorem biprod_iso_map_comp_desc [HasBinaryBiproducts C] {I : Type*} {X K Q Y R : C}
    (L M : I → C) (t : ∀ i, L i ⟶ M i) (c : ∀ i, Y ⟶ M i) (v : K ⟶ Q)
    (σ : X ⊞ K ≅ Y) (α : R ≅ X ⊞ Q) {i j : I} (h : j = i) (m : X ⟶ L i) (r : R ⟶ L j)
    (hr : r = α.hom ≫ biprod.desc m 0 ≫ eqToHom (congrArg L h.symm))
    (hc : σ.hom ≫ c i = biprod.desc (m ≫ t i) 0) :
    (σ.inv ≫ biprod.map (𝟙 X) v ≫ α.inv) ≫ r ≫ t j = c j := by
  subst h
  rw [← cancel_epi σ.hom, hc, hr]
  apply biprod.hom_ext' <;> simp

end HodgeAtoms
