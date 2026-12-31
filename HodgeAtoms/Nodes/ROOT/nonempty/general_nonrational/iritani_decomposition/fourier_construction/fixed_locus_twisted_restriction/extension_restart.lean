module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path.api

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Being on the way to the total object does not change when the partial
total object and the partial sum are replaced by isomorphic ones. -/
theorem bigJFixed_extension_restart (good : C → Prop) {X Z : C} {n : ℕ} (Pi : Fin (n + 1) → C)
    (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧) {G₀ : C} (p₀ : X ⟶ G₀) (w₀ : Z ⟶ G₀) {G P G' P' : C}
    {p : X ⟶ G} {t : G ⟶ P} {w : Z ⟶ G} {p' : X ⟶ G'} {t' : G' ⟶ P'} {w' : Z ⟶ G'}
    {d' : P' ⟶ ⨁ Pi} (a : G ≅ G') (j : P ≅ P') (hp : p ≫ a.hom = p')
    (ht : t ≫ j.hom = a.hom ≫ t') (hw : w ≫ a.hom = w')
    (h : bigJFixed_extension_path good Pi mi p₀ w₀ p' t' w' d') :
    bigJFixed_extension_path good Pi mi p₀ w₀ p t w (j.hom ≫ d') := by
  subst hp hw
  rw [bigJFixed_extension_path_iff] at h ⊢
  intro E hE e U i v u y h2 h3 hiu R Y pc tc dc hc c₀ hc₀ v₀ hv₀
  have hjj : biprod.map j.hom (𝟙 E) ≫ biprod.map j.inv (𝟙 E) = 𝟙 (P ⊞ E) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_map_assoc, biprod.inl_map, j.hom_inv_id_assoc, Category.comp_id]
    · rw [biprod.inr_map_assoc, biprod.inr_map, Category.id_comp, Category.id_comp,
        Category.comp_id]
  have hjj' : biprod.map j.inv (𝟙 E) ≫ biprod.map j.hom (𝟙 E) = 𝟙 (P' ⊞ E) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_map_assoc, biprod.inl_map, j.inv_hom_id_assoc, Category.comp_id]
    · rw [biprod.inr_map_assoc, biprod.inr_map, Category.id_comp, Category.id_comp,
        Category.comp_id]
  have hmap : biprod.map (j.hom ≫ d') (𝟙 E) =
      biprod.map j.hom (𝟙 E) ≫ biprod.map d' (𝟙 E) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_map_assoc, biprod.inl_map, biprod.inl_map, Category.assoc]
    · simp only [biprod.inr_map_assoc, biprod.inr_map, Category.id_comp]
  have h2' : Triangle.mk (a.inv ≫ i) v (e ≫ (p ≫ a.hom)⟦(1 : ℤ)⟧') ∈ distTriang C := by
    refine isomorphic_distinguished _ h2 _
      (Triangle.isoMk _ _ a.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · change (a.inv ≫ i) ≫ 𝟙 U = a.inv ≫ i
      rw [Category.comp_id]
    · change v ≫ 𝟙 E = 𝟙 U ≫ v
      rw [Category.comp_id, Category.id_comp]
    · change (e ≫ (p ≫ a.hom)⟦(1 : ℤ)⟧') ≫ a.inv⟦(1 : ℤ)⟧' = 𝟙 E ≫ e ≫ p⟦(1 : ℤ)⟧'
      rw [Category.id_comp, Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc,
        a.hom_inv_id, Category.comp_id]
  have h3' : Triangle.mk ((p ≫ a.hom) ≫ a.inv ≫ i) (u ≫ biprod.map j.hom (𝟙 E))
      (biprod.map j.inv (𝟙 E) ≫ y) ∈ distTriang C := by
    refine isomorphic_distinguished _ h3 _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      ⟨biprod.map j.inv (𝟙 E), biprod.map j.hom (𝟙 E), hjj', hjj⟩ ?_ ?_ ?_)
    · change ((p ≫ a.hom) ≫ a.inv ≫ i) ≫ 𝟙 U = 𝟙 X ≫ p ≫ i
      rw [Category.comp_id, Category.id_comp, Category.assoc, a.hom_inv_id_assoc]
    · change (u ≫ biprod.map j.hom (𝟙 E)) ≫ biprod.map j.inv (𝟙 E) = 𝟙 U ≫ u
      rw [Category.assoc, hjj, Category.comp_id, Category.id_comp]
    · change (biprod.map j.inv (𝟙 E) ≫ y) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = biprod.map j.inv (𝟙 E) ≫ y
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hiu' : (a.inv ≫ i) ≫ u ≫ biprod.map j.hom (𝟙 E) = t' ≫ biprod.inl := by
    rw [Category.assoc, reassoc_of% hiu, biprod.inl_map, reassoc_of% ht, a.inv_hom_id_assoc]
  obtain ⟨C', J, h₁, h₂, h₃, h₄, h₅⟩ :=
    h E hE e U (a.inv ≫ i) v _ _ h2' h3' hiu' R Y pc tc dc hc c₀ hc₀ v₀ hv₀
  refine ⟨C', J, ?_, ?_, ?_, ?_, h₅⟩
  · simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h₁
  · simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h₂
  · rw [h₃, hmap]
    simp only [Category.assoc]
  · rw [hmap, Category.assoc, h₄, ← Category.assoc, hjj, Category.id_comp]

end HodgeAtoms.Stack
