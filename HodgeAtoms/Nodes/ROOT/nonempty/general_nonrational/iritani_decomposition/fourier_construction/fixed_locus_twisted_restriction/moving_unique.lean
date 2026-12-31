module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_domain

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Two distinguished triangles whose middle maps correspond under isomorphisms of their second
and third vertices, each with an operator on the third vertex compatible with one loop on the
second vertex and trivial on the last vertex: the complements of the unipotent spectral summands
of the two operators are isomorphic. -/
theorem bigJFixed_moving_unique {A H G G' D D' : C}
    {p : H ⟶ G} {t : G ⟶ D} {m : D ⟶ H⟦(1 : ℤ)⟧}
    {g : A ⟶ G'} {t' : G' ⟶ D'} {m' : D' ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk p t m ∈ distTriang C) (h' : Triangle.mk g t' m' ∈ distTriang C)
    (a : G ≅ G') (θ : D ≅ D') (hθ : t ≫ θ.hom = a.hom ≫ t')
    {l : G ⟶ G} {v : G' ⟶ G'} (hl : l ≫ a.hom = a.hom ≫ v)
    {y : D ⟶ D} (hy₁ : t ≫ y = l ≫ t) (hy₂ : y ≫ m = m)
    {u : D' ⟶ D'} (h₁ : 𝟙 _ ≫ g = g ≫ v) (h₂ : v ≫ t' = t' ≫ u)
    (h₃ : u ≫ m' = m' ≫ (𝟙 A)⟦(1 : ℤ)⟧')
    {I₁ C₁ I₂ C₂ : C} [HasBinaryBiproduct I₁ C₁] [HasBinaryBiproduct I₂ C₂]
    {P₁ : Retract I₁ D} (k₁ : I₁ ⊞ C₁ ≅ D)
    (hP₁ : bigJFixed_spectral_retract (((y - 𝟙 D) ≫ (y - 𝟙 D)) ≫ (y - 𝟙 D) ≫ (y - 𝟙 D)) P₁)
    (hi₁ : biprod.inl ≫ k₁.hom = P₁.i) (hr₁ : k₁.inv ≫ biprod.fst = P₁.r)
    {P₂ : Retract I₂ D'} (k₂ : I₂ ⊞ C₂ ≅ D')
    (hP₂ : bigJFixed_spectral_retract
      (((u - 𝟙 D') ≫ (u - 𝟙 D')) ≫ (u - 𝟙 D') ≫ (u - 𝟙 D')) P₂)
    (hi₂ : biprod.inl ≫ k₂.hom = P₂.i) (hr₂ : k₂.inv ≫ biprod.fst = P₂.r) :
    Nonempty (C₁ ≅ C₂) := by
  have hd : Triangle.mk (g ≫ a.inv) t (θ.hom ≫ m') ∈ distTriang C := by
    refine isomorphic_distinguished _ h' _ (Triangle.isoMk _ _ (Iso.refl _) a θ ?_ ?_ ?_)
    · simp
    · exact hθ
    · simp
  have hal : a.inv ≫ l = v ≫ a.inv := by
    rw [← cancel_mono a.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hl, Iso.inv_hom_id_assoc]
  have ha : 𝟙 _ ≫ (g ≫ a.inv) = (g ≫ a.inv) ≫ l := by
    rw [Category.id_comp, Category.assoc, hal, ← Category.assoc, ← h₁, Category.id_comp]
  have ht : l ≫ t = t ≫ θ.hom ≫ u ≫ θ.inv := by
    calc l ≫ t = l ≫ t ≫ θ.hom ≫ θ.inv := by rw [Iso.hom_inv_id, Category.comp_id]
      _ = l ≫ (a.hom ≫ t') ≫ θ.inv := by rw [← hθ, Category.assoc]
      _ = (l ≫ a.hom) ≫ t' ≫ θ.inv := by simp only [Category.assoc]
      _ = (a.hom ≫ v) ≫ t' ≫ θ.inv := by rw [hl]
      _ = a.hom ≫ (v ≫ t') ≫ θ.inv := by simp only [Category.assoc]
      _ = a.hom ≫ (t' ≫ u) ≫ θ.inv := by rw [h₂]
      _ = (a.hom ≫ t') ≫ u ≫ θ.inv := by simp only [Category.assoc]
      _ = (t ≫ θ.hom) ≫ u ≫ θ.inv := by rw [hθ]
      _ = _ := by simp only [Category.assoc]
  have hb : (θ.hom ≫ u ≫ θ.inv) ≫ (θ.hom ≫ m') = (θ.hom ≫ m') ≫ (𝟙 A)⟦(1 : ℤ)⟧' := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, h₃]
  obtain ⟨-, hu₁, hu₂⟩ := bigJFixed_series_domain hd h l (θ.hom ≫ u ≫ θ.inv) ha ht hb
  have hz : (y - 𝟙 D) ≫ m = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, hy₂, sub_self]
  have hconj : θ.hom ≫ (u - 𝟙 D') ≫ θ.inv = θ.hom ≫ u ≫ θ.inv - 𝟙 D := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Iso.hom_inv_id]
  have hz' : (θ.hom ≫ (u - 𝟙 D') ≫ θ.inv) ≫ m = 0 := by
    rw [hconj, Preadditive.sub_comp, Category.id_comp, hu₂, sub_self]
  have hker : ∀ ⦃W : C⦄ (s : W ⟶ D), s ≫ m = 0 →
      s ≫ (y - 𝟙 D) = s ≫ θ.hom ≫ (u - 𝟙 D') ≫ θ.inv := by
    intro W s hs
    obtain ⟨s', hs'⟩ := Triangle.coyoneda_exact₃ _ h s hs
    have hs'' : s = s' ≫ t := hs'
    subst hs''
    rw [hconj]
    simp only [Preadditive.comp_sub, Category.assoc, hy₁, hu₁]
  have hpow : ((θ.hom ≫ (u - 𝟙 D') ≫ θ.inv) ≫ (θ.hom ≫ (u - 𝟙 D') ≫ θ.inv)) ≫
      (θ.hom ≫ (u - 𝟙 D') ≫ θ.inv) ≫ (θ.hom ≫ (u - 𝟙 D') ≫ θ.inv) =
      θ.hom ≫ (((u - 𝟙 D') ≫ (u - 𝟙 D')) ≫ (u - 𝟙 D') ≫ (u - 𝟙 D')) ≫ θ.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hP₂' := bigJFixed_spectral_transport P₂ θ _ hP₂
  rw [← hpow] at hP₂'
  have hz0 := bigJFixed_spectral_complement_zero hz hker hP₁ hP₂'
  have hz0' := bigJFixed_spectral_complement_zero hz' (fun W s hs => (hker s hs).symm) hP₂' hP₁
  have ei : (P₂.trans θ.symm.retract).i = P₂.i ≫ θ.inv := rfl
  have er : (P₂.trans θ.symm.retract).r = θ.hom ≫ P₂.r := rfl
  refine bigJFixed_spectral_complement_iso k₁ (k₂ ≪≫ θ.symm) hi₁ hr₁ ?_ ?_ hz0 hz0'
  · rw [ei, ← hi₂, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  · rw [er, ← hr₂, Iso.trans_inv, Iso.symm_inv, Category.assoc]

end HodgeAtoms.Stack
