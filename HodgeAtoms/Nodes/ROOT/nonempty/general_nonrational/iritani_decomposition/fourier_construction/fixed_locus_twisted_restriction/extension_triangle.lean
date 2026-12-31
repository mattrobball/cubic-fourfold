module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_summand

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Cut an extension triangle together with its total triangle. The
extension of `E` by `G` and its triangle over `X` with third term `P ⊞ E`
pass along the cut `K ⟶ G ⟶ R` to the extension of `E` by `R` and a
triangle over `X` with third term `V ⊞ E`, where `V` is the cone of
`K ⟶ P`, compatibly with all the comparison arrows, when there is no
nonzero arrow from `K⟦1⟧` to `V ⊞ E`. -/
theorem bigJFixed_extension_triangle {X G P U E K R V : C} {p : X ⟶ G} {t : G ⟶ P}
    {i : G ⟶ U} {v : U ⟶ E} (e : E ⟶ X⟦(1 : ℤ)⟧) {u : U ⟶ P ⊞ E} {y : P ⊞ E ⟶ X⟦(1 : ℤ)⟧}
    {a : K ⟶ G} {c : G ⟶ R} {b : R ⟶ K⟦(1 : ℤ)⟧} {r : P ⟶ V} {δ : V ⟶ K⟦(1 : ℤ)⟧}
    (k : R ⟶ V)
    (h2 : Triangle.mk i v (e ≫ p⟦(1 : ℤ)⟧') ∈ distTriang C)
    (h3 : Triangle.mk (p ≫ i) u y ∈ distTriang C) (hiu : i ≫ u = t ≫ biprod.inl)
    (h4 : Triangle.mk a c b ∈ distTriang C) (h5 : Triangle.mk (a ≫ t) r δ ∈ distTriang C)
    (htr : t ≫ r = c ≫ k) (orth : ∀ f : K⟦(1 : ℤ)⟧ ⟶ V ⊞ E, f = 0) :
    ∃ (U' : C) (cU : U ⟶ U') (i' : R ⟶ U') (v' : U' ⟶ E) (u' : U' ⟶ V ⊞ E)
      (y' : V ⊞ E ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk i' v' (e ≫ (p ≫ c)⟦(1 : ℤ)⟧') ∈ distTriang C ∧
      Triangle.mk (p ≫ c ≫ i') u' y' ∈ distTriang C ∧
      i ≫ cU = c ≫ i' ∧ cU ≫ u' = u ≫ biprod.map r (𝟙 E) ∧
      biprod.map r (𝟙 E) ≫ y' = y ∧ i' ≫ u' = k ≫ biprod.inl := by
  obtain ⟨U', cU, b', i', v', hA1, hA2, hiC, -, -, -⟩ := bigJFixed_extension_cut p e h4 h2
  obtain ⟨W, w, ω, hB⟩ := distinguished_cocone_triangle ((p ≫ i) ≫ cU)
  obtain ⟨m₁, m₃, c1, c2, -, -, mem⟩ :=
    Triangulated.someOctahedron rfl h3 (rot_of_distTriang _ hA1) hB
  have c1' : u ≫ m₁ = cU ≫ w := c1
  have c2' : m₁ ≫ ω = y := c2
  have hS := rot_of_distTriang _ (bigJFixed_triangle_summand h5 E)
  have comm : (-((a ≫ t) ≫ (biprod.inl : P ⟶ P ⊞ E))⟦(1 : ℤ)⟧') ≫ (𝟙 (P ⊞ E))⟦(1 : ℤ)⟧' =
      𝟙 (K⟦(1 : ℤ)⟧) ≫ (-(a ≫ i)⟦(1 : ℤ)⟧') ≫ u⟦(1 : ℤ)⟧' := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Preadditive.neg_comp,
      ← Functor.map_comp]
    simp only [Category.assoc, hiu]
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : V ⊞ E ⟶ W, biprod.map r (𝟙 E) ≫ θ = 𝟙 (P ⊞ E) ≫ m₁ ∧
      (biprod.fst ≫ δ) ≫ 𝟙 (K⟦(1 : ℤ)⟧) = θ ≫ m₃ :=
    complete_distinguished_triangle_morphism₂ _ _ hS mem (𝟙 _) (𝟙 _) comm
  have hθ1' : biprod.map r (𝟙 E) ≫ θ = m₁ := by rw [hθ1, Category.id_comp]
  let φ : Triangle.mk (biprod.map r (𝟙 E)) (biprod.fst ≫ δ)
        (-((a ≫ t) ≫ (biprod.inl : P ⟶ P ⊞ E))⟦(1 : ℤ)⟧') ⟶
      Triangle.mk m₁ m₃ ((-(a ≫ i)⟦(1 : ℤ)⟧') ≫ u⟦(1 : ℤ)⟧') :=
    { hom₁ := 𝟙 _
      hom₂ := θ
      hom₃ := 𝟙 _
      comm₁ := hθ1
      comm₂ := hθ2
      comm₃ := comm }
  have hθ : IsIso θ := isIso₂_of_isIso₁₃ φ hS mem
    (inferInstanceAs (IsIso (𝟙 _))) (inferInstanceAs (IsIso (𝟙 _)))
  have hm1 : m₁ ≫ inv θ = biprod.map r (𝟙 E) := by rw [IsIso.comp_inv_eq, hθ1']
  have e1 : cU ≫ w ≫ inv θ = u ≫ biprod.map r (𝟙 E) := by
    rw [← Category.assoc, ← c1', Category.assoc, hm1]
  refine ⟨U', cU, i', v', w ≫ inv θ, θ ≫ ω, hA2, ?_, hiC, e1, ?_, ?_⟩
  · refine isomorphic_distinguished _ hB _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (asIso θ) ?_ ?_ ?_)
    · change (p ≫ c ≫ i') ≫ 𝟙 U' = 𝟙 X ≫ (p ≫ i) ≫ cU
      rw [Category.comp_id, Category.id_comp, Category.assoc, hiC]
    · change (w ≫ inv θ) ≫ θ = 𝟙 U' ≫ w
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    · change (θ ≫ ω) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = θ ≫ ω
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [← Category.assoc, hθ1', c2']
  · have hc : c ≫ (i' ≫ w ≫ inv θ - k ≫ biprod.inl) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc c i', ← hiC, Category.assoc, e1,
        reassoc_of% hiu, biprod.inl_map, reassoc_of% htr, sub_self]
    obtain ⟨f, hf⟩ : ∃ f : K⟦(1 : ℤ)⟧ ⟶ V ⊞ E, i' ≫ w ≫ inv θ - k ≫ biprod.inl = b ≫ f :=
      Triangle.yoneda_exact₂ _ (rot_of_distTriang _ h4) _ hc
    rw [orth f, comp_zero] at hf
    exact sub_eq_zero.mp hf

end HodgeAtoms.Stack
