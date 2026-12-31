module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_path.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extension_tail
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biprod_assoc

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- One more summand. Let `G₁` be on the way to the total object for all but
the last summand. Let `G` map to an object `Q` that contains `G₁` with the
last summand as cone, with the same fibre `K` for `G ⟶ Q` and for the map of
partial sums, and with no map from the shift of `K` to a good object. If the
last summand has its own extension of `X` inside `Q`, then `G` is on the way
to the total object for all the summands. -/
theorem bigJFixed_extension_step (good : C → Prop)
    (hgood : ∀ A B : C, good A → good B → good (A ⊞ B)) {X Z : C} {n : ℕ}
    (Pi : Fin (n + 2) → C) (mi : ∀ i, Pi i ⟶ X⟦(1 : ℤ)⟧) {G₀ : C} (p₀ : X ⟶ G₀) (w₀ : Z ⟶ G₀)
    {G₁ P₁ : C} {p₁ : X ⟶ G₁} {t₁ : G₁ ⟶ P₁} {w₁ : Z ⟶ G₁}
    {d₁ : P₁ ⟶ ⨁ fun i : Fin (n + 1) => Pi i.castSucc}
    (h : bigJFixed_extension_path good (fun i : Fin (n + 1) => Pi i.castSucc)
      (fun i => mi i.castSucc) p₀ w₀ p₁ t₁ w₁ d₁)
    {K G P Q G₂ : C} {p : X ⟶ G} {t : G ⟶ P} {w : Z ⟶ G}
    {a : K ⟶ G} {c : G ⟶ Q} {b : Q ⟶ K⟦(1 : ℤ)⟧}
    {r : P ⟶ P₁ ⊞ Pi (Fin.last (n + 1))} {δ : P₁ ⊞ Pi (Fin.last (n + 1)) ⟶ K⟦(1 : ℤ)⟧}
    (k : Q ⟶ P₁ ⊞ Pi (Fin.last (n + 1))) {c₁ : G₁ ⟶ Q} {v₂ : Q ⟶ Pi (Fin.last (n + 1))}
    (h4 : Triangle.mk a c b ∈ distTriang C) (h5 : Triangle.mk (a ≫ t) r δ ∈ distTriang C)
    (h6 : Triangle.mk c₁ v₂ (mi (Fin.last (n + 1)) ≫ p₁⟦(1 : ℤ)⟧') ∈ distTriang C)
    (orth : ∀ T : C, good T → ∀ f : K⟦(1 : ℤ)⟧ ⟶ T, f = 0)
    (hP₁ : good P₁) (hI : good (Pi (Fin.last (n + 1))))
    (htr : t ≫ r = c ≫ k) (hk₁ : c₁ ≫ k = t₁ ≫ biprod.inl) (hpc : p ≫ c = p₁ ≫ c₁)
    (hwc : w ≫ c = w₁ ≫ c₁)
    {p₂ : X ⟶ G₂} {t₂ : G₂ ⟶ Pi (Fin.last (n + 1))} (c₂ : G₂ ⟶ Q)
    (h7 : Triangle.mk p₂ t₂ (mi (Fin.last (n + 1))) ∈ distTriang C)
    (hk₂ : c₂ ≫ k = t₂ ≫ biprod.inr)
    (Ξ : (⨁ fun i : Fin (n + 1) => Pi i.castSucc) ⊞ Pi (Fin.last (n + 1)) ≅ ⨁ Pi)
    (hΞ₁ : ∀ i : Fin (n + 1), biproduct.ι (fun i : Fin (n + 1) => Pi i.castSucc) i ≫
      biprod.inl ≫ Ξ.hom = biproduct.ι Pi i.castSucc)
    (hΞ₂ : biprod.inr ≫ Ξ.hom = biproduct.ι Pi (Fin.last (n + 1))) :
    bigJFixed_extension_path good Pi mi p₀ w₀ p t w
      ((r ≫ biprod.map d₁ (𝟙 _)) ≫ Ξ.hom) := by
  have h' := (bigJFixed_extension_path_iff good (fun i : Fin (n + 1) => Pi i.castSucc)
    (fun i => mi i.castSucc) p₀ w₀ p₁ t₁ w₁ d₁).1 h
  refine (bigJFixed_extension_path_iff good Pi mi p₀ w₀ p t w _).2 ?_
  intro E hE e U i v u y h2 h3 hiu R Y pc tc dc hc c₀ hc₀ v₀ hv₀
  obtain ⟨U', cU, i', v', u', y', hA, hB, hC, hD, hEy, hF⟩ :=
    bigJFixed_extension_triangle e k h2 h3 hiu h4 h5 htr
      (orth _ (hgood _ _ (hgood _ _ hP₁ hI) hE))
  rw [hpc] at hA
  rw [reassoc_of% hpc] at hB
  obtain ⟨w', hG, -, -⟩ := bigJFixed_extension_compose p₁ (mi (Fin.last (n + 1))) e h6 hA
  obtain ⟨α, β, hα₁, hα₂, hβ₁, hβ₂, hnat⟩ :
      ∃ (α : (P₁ ⊞ Pi (Fin.last (n + 1))) ⊞ E ≅ P₁ ⊞ (Pi (Fin.last (n + 1)) ⊞ E))
        (β : ((⨁ fun i : Fin (n + 1) => Pi i.castSucc) ⊞ Pi (Fin.last (n + 1))) ⊞ E ≅
          (⨁ fun i : Fin (n + 1) => Pi i.castSucc) ⊞ (Pi (Fin.last (n + 1)) ⊞ E)),
        biprod.inl ≫ biprod.inl ≫ α.hom = biprod.inl ∧
        biprod.inl ≫ biprod.inr ≫ α.inv = biprod.inr ≫ biprod.inl ∧
        biprod.inl ≫ biprod.inl ≫ β.hom = biprod.inl ∧
        biprod.inr ≫ biprod.inl ≫ β.hom = biprod.inl ≫ biprod.inr ∧
        biprod.map (biprod.map d₁ (𝟙 (Pi (Fin.last (n + 1))))) (𝟙 E) ≫ β.hom =
          α.hom ≫ biprod.map d₁ (biprod.map (𝟙 (Pi (Fin.last (n + 1)))) (𝟙 E)) :=
    ⟨biprod.associator _ _ _, biprod.associator _ _ _, bigJFixed_biprod_assoc_hom_inl _ _ _,
      bigJFixed_biprod_assoc_inv_mid _ _ _, bigJFixed_biprod_assoc_hom_inl _ _ _,
      bigJFixed_biprod_assoc_hom_mid _ _ _, biprod.associator_natural _ _ _⟩
  have h3₁ : Triangle.mk (p₁ ≫ c₁ ≫ i') (u' ≫ α.hom) (α.inv ≫ y') ∈ distTriang C := by
    refine isomorphic_distinguished _ hB _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) α.symm ?_ ?_ ?_)
    · change (p₁ ≫ c₁ ≫ i') ≫ 𝟙 U' = 𝟙 X ≫ p₁ ≫ c₁ ≫ i'
      rw [Category.comp_id, Category.id_comp]
    · change (u' ≫ α.hom) ≫ α.inv = 𝟙 U' ≫ u'
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · change (α.inv ≫ y') ≫ (𝟙 X)⟦(1 : ℤ)⟧' = α.inv ≫ y'
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hiu₁ : (c₁ ≫ i') ≫ u' ≫ α.hom = t₁ ≫ biprod.inl := by
    rw [Category.assoc, reassoc_of% hF, reassoc_of% hk₁, hα₁]
  obtain ⟨Θ, hΘ⟩ := bigJFixed_extension_tail Pi mi e
  have hv₀₁ : Triangle.mk c₀ (v₀ ≫ Θ.hom)
      (biprod.desc (biproduct.desc fun j : Fin n => mi j.succ.castSucc)
        (biprod.desc (mi (Fin.last (n + 1))) e) ≫ p₀⟦(1 : ℤ)⟧') ∈ distTriang C := by
    refine isomorphic_distinguished _ hv₀ _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) Θ.symm ?_ ?_ ?_)
    · change c₀ ≫ 𝟙 R = 𝟙 G₀ ≫ c₀
      rw [Category.comp_id, Category.id_comp]
    · change (v₀ ≫ Θ.hom) ≫ Θ.inv = 𝟙 R ≫ v₀
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · change (biprod.desc (biproduct.desc fun j : Fin n => mi j.succ.castSucc)
        (biprod.desc (mi (Fin.last (n + 1))) e) ≫ p₀⟦(1 : ℤ)⟧') ≫ (𝟙 G₀)⟦(1 : ℤ)⟧' =
        Θ.inv ≫ biprod.desc (biproduct.desc fun j : Fin (n + 1) => mi j.succ) e ≫ p₀⟦(1 : ℤ)⟧'
      rw [CategoryTheory.Functor.map_id, Category.comp_id, reassoc_of% hΘ]
  obtain ⟨C₁, J₁, k₁, k₂, k₃, k₄, k₅⟩ := h' (Pi (Fin.last (n + 1)) ⊞ E) (hgood _ _ hI hE)
    (biprod.desc (mi (Fin.last (n + 1))) e) U' (c₁ ≫ i') w' (u' ≫ α.hom) (α.inv ≫ y') hG h3₁
    hiu₁ R Y pc tc dc hc c₀ hc₀ (v₀ ≫ Θ.hom) hv₀₁
  obtain ⟨J, hJ⟩ : ∃ J : (⨁ Pi) ⊞ E ≅ Y,
      J.hom = biprod.map Ξ.inv (𝟙 E) ≫ β.hom ≫ J₁.hom :=
    ⟨(biprod.mapIso Ξ (Iso.refl E)).symm ≪≫ β ≪≫ J₁, rfl⟩
  have m1 : biprod.map ((r ≫ biprod.map d₁ (𝟙 (Pi (Fin.last (n + 1))))) ≫ Ξ.hom) (𝟙 E) ≫
      biprod.map Ξ.inv (𝟙 E) =
      biprod.map r (𝟙 E) ≫ biprod.map (biprod.map d₁ (𝟙 (Pi (Fin.last (n + 1))))) (𝟙 E) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [biprod.inl_map_assoc, biprod.inl_map, Category.assoc, Iso.hom_inv_id_assoc]
    · simp only [biprod.inr_map_assoc, biprod.inr_map, Category.id_comp]
  have m3 : biprod.map (𝟙 (Pi (Fin.last (n + 1)))) (𝟙 E) = 𝟙 (Pi (Fin.last (n + 1)) ⊞ E) := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_map, Category.id_comp, Category.comp_id]
    · rw [biprod.inr_map, Category.id_comp, Category.comp_id]
  obtain ⟨Dd, hDd⟩ : ∃ Dd : P ⟶ ⨁ Pi,
      Dd = (r ≫ biprod.map d₁ (𝟙 (Pi (Fin.last (n + 1))))) ≫ Ξ.hom := ⟨_, rfl⟩
  rw [← hDd] at m1 ⊢
  have K : biprod.map Dd (𝟙 E) ≫ J.hom =
      biprod.map r (𝟙 E) ≫ α.hom ≫ biprod.map d₁ (𝟙 (Pi (Fin.last (n + 1)) ⊞ E)) ≫ J₁.hom := by
    rw [hJ, reassoc_of% m1, reassoc_of% hnat, m3]
  refine ⟨cU ≫ C₁, J, ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [Category.assoc, reassoc_of% hC, reassoc_of% hpc]
    simpa only [Category.assoc] using k₁
  · rw [Category.assoc, reassoc_of% hC, reassoc_of% hwc]
    simpa only [Category.assoc] using k₂
  · rw [K, Category.assoc, k₃]
    simp only [Category.assoc]
    rw [reassoc_of% hD]
  · rw [reassoc_of% K, k₄, Iso.hom_inv_id_assoc, hEy]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · change ∃ g : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧, biproduct.ι Pi (Fin.last (n + 1)) ≫ biprod.inl ≫
        J.hom ≫ dc = mi (Fin.last (n + 1)) ≫ g
      have k₄' : biprod.inr ≫ J₁.hom ≫ dc = biprod.inr ≫ α.inv ≫ y' := by
        rw [← k₄, biprod.inr_map_assoc, Category.id_comp]
      have hl : biproduct.ι Pi (Fin.last (n + 1)) ≫ biprod.inl ≫ J.hom ≫ dc =
          biprod.inr ≫ biprod.inl ≫ y' := by
        rw [← hΞ₂, hJ]
        simp only [Category.assoc, biprod.inl_map_assoc, Iso.hom_inv_id_assoc]
        rw [reassoc_of% hβ₂, k₄', reassoc_of% hα₂]
      have huy : u' ≫ y' = 0 := comp_distTriang_mor_zero₂₃ _ hB
      have hz : t₂ ≫ (biprod.inr : Pi (Fin.last (n + 1)) ⟶ P₁ ⊞ Pi (Fin.last (n + 1))) ≫
          biprod.inl ≫ y' = 0 := by
        rw [← reassoc_of% hk₂, ← reassoc_of% hF, huy, comp_zero, comp_zero]
      obtain ⟨g, hg⟩ : ∃ g : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧,
          (biprod.inr : Pi (Fin.last (n + 1)) ⟶ P₁ ⊞ Pi (Fin.last (n + 1))) ≫
            biprod.inl ≫ y' = mi (Fin.last (n + 1)) ≫ g :=
        Triangle.yoneda_exact₃ _ h7 _ hz
      exact ⟨g, hl.trans hg⟩
    · change ∃ g : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧, biproduct.ι Pi j'.succ.castSucc ≫ biprod.inl ≫
        J.hom ≫ dc = mi j'.succ.castSucc ≫ g
      obtain ⟨g, hg⟩ := k₅ j'
      refine ⟨g, ?_⟩
      rw [← hΞ₁ j'.succ, hJ]
      simp only [Category.assoc, biprod.inl_map_assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hβ₁]
      exact hg

end HodgeAtoms.Stack
