module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path.api

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Adding a zero object to the cone of a distinguished triangle keeps it
distinguished. -/
theorem bigJFixed_triangle_zero_summand {A B Z E : C} {f : A ⟶ B} {g : B ⟶ Z}
    {h : Z ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (hE : IsZero E) :
    Triangle.mk f (g ≫ (biprod.inl : Z ⟶ Z ⊞ E)) (biprod.fst ≫ h) ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (isoBiprodZero hE).symm ?_ ?_ ?_)
  · change f ≫ 𝟙 B = 𝟙 A ≫ f
    rw [Category.comp_id, Category.id_comp]
  · change (g ≫ biprod.inl) ≫ biprod.fst = 𝟙 B ≫ g
    rw [Category.assoc, biprod.inl_fst, Category.comp_id, Category.id_comp]
  · change (biprod.fst ≫ h) ≫ (𝟙 A)⟦(1 : ℤ)⟧' = biprod.fst ≫ h
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- An object on the way to the total object, with its own distinguished
triangle over `X`, compares with every total triangle that contains the centre
with the remaining summands as cone. -/
theorem bigJFixed_extension_end (good : C → Prop) {E : C} (hE : IsZero E) (hgE : good E)
    {X Z : C} {n : ℕ} (Pi : Fin (n + 1) → C)
    (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧) {G₀ : C} {p₀ : X ⟶ G₀} {w₀ : Z ⟶ G₀} {G P : C}
    {p : X ⟶ G} {t : G ⟶ P} {w : Z ⟶ G} {d : P ⟶ ⨁ Pi}
    (h : bigJFixed_extension_path good Pi mi p₀ w₀ p t w d)
    {m : P ⟶ X⟦(1 : ℤ)⟧} (hm : Triangle.mk p t m ∈ distTriang C)
    {R Y : C} {pc : X ⟶ R} {tc : R ⟶ Y} {dc : Y ⟶ X⟦(1 : ℤ)⟧}
    (hc : Triangle.mk pc tc dc ∈ distTriang C) (c₀ : G₀ ⟶ R) (hc₀ : p₀ ≫ c₀ = pc)
    {v : R ⟶ ⨁ fun j : Fin n => Pi j.succ}
    (hv : Triangle.mk c₀ v ((biproduct.desc fun j : Fin n => mi j.succ) ≫ p₀⟦(1 : ℤ)⟧') ∈
      distTriang C) :
    ∃ (C' : G ⟶ R) (J : ⨁ Pi ≅ Y), p ≫ C' = pc ∧ w ≫ C' = w₀ ≫ c₀ ∧
      C' ≫ tc = t ≫ d ≫ J.hom ∧ (d ≫ J.hom) ≫ dc = m ∧
      ∀ j : Fin n, ∃ h : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧,
        biproduct.ι Pi j.succ ≫ J.hom ≫ dc = mi j.succ ≫ h := by
  rw [bigJFixed_extension_path_iff] at h
  have h2 : Triangle.mk (𝟙 G) (0 : G ⟶ E) ((0 : E ⟶ X⟦(1 : ℤ)⟧) ≫ p⟦(1 : ℤ)⟧') ∈
      distTriang C := by
    refine isomorphic_distinguished _ (contractible_distinguished G) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hE.iso (isZero_zero C)) ?_ ?_ ?_)
    · change 𝟙 G ≫ 𝟙 G = 𝟙 G ≫ 𝟙 G
      rfl
    · exact (isZero_zero C).eq_of_tgt _ _
    · exact hE.eq_of_src _ _
  have h3 : Triangle.mk (p ≫ 𝟙 G) (t ≫ (biprod.inl : P ⟶ P ⊞ E)) (biprod.fst ≫ m) ∈
      distTriang C := by
    rw [Category.comp_id]
    exact bigJFixed_triangle_zero_summand hm hE
  have hd : biprod.desc (biproduct.desc fun j : Fin n => mi j.succ) (0 : E ⟶ X⟦(1 : ℤ)⟧) =
      biprod.fst ≫ biproduct.desc fun j : Fin n => mi j.succ := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc, biprod.inl_fst_assoc]
    · rw [biprod.inr_desc, biprod.inr_fst_assoc, zero_comp]
  have hv₀ : Triangle.mk c₀ (v ≫ (biprod.inl : _ ⟶ (⨁ fun j : Fin n => Pi j.succ) ⊞ E))
      (biprod.desc (biproduct.desc fun j : Fin n => mi j.succ) (0 : E ⟶ X⟦(1 : ℤ)⟧) ≫
        p₀⟦(1 : ℤ)⟧') ∈ distTriang C := by
    rw [hd, Category.assoc]
    exact bigJFixed_triangle_zero_summand hv hE
  obtain ⟨C', J, h₁, h₂, h₃, h₄, h₅⟩ := h E hgE 0 G (𝟙 G) 0 _ _ h2 h3 (Category.id_comp _)
    R Y pc tc dc hc c₀ hc₀ _ hv₀
  obtain ⟨J', hJ'⟩ : ∃ J' : ⨁ Pi ≅ Y, J'.hom = biprod.inl ≫ J.hom :=
    ⟨isoBiprodZero hE ≪≫ J, rfl⟩
  refine ⟨C', J', ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [← h₁, Category.comp_id]
  · rw [← h₂, Category.comp_id]
  · rw [h₃, hJ', Category.assoc, biprod.inl_map_assoc]
  · rw [hJ', Category.assoc, Category.assoc, ← biprod.inl_map_assoc d (𝟙 E), h₄,
      biprod.inl_fst_assoc]
  · obtain ⟨k, hk⟩ := h₅ j
    refine ⟨k, ?_⟩
    rw [hJ', Category.assoc]
    exact hk

end HodgeAtoms.Stack
