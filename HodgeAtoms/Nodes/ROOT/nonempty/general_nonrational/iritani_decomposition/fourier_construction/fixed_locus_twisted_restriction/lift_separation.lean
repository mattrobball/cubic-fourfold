module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_bijective

public section
open CategoryTheory CategoryTheory.Preadditive
namespace HodgeAtoms

/-- A separated action and its invariant quotient splitting lift from
degree zero homology to complexes concentrated in degree zero. -/
theorem bigJFixed_lift_separation {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V A B : C} {X Y : DerivedCategory C}
    (e : X ≅ (DerivedCategory.singleFunctor C 0).obj U)
    (f : Y ≅ (DerivedCategory.singleFunctor C 0).obj V)
    (δ : X ⟶ Y) (σ : X ⟶ X) (d : A ⟶ B) (s : B ⟶ A) (Φ : A ⟶ A) :
    let H := DerivedCategory.homologyFunctor C 0
    ∀ (w : H.obj X ≅ A) (z : H.obj Y ≅ B),
    H.map δ ≫ z.hom = w.hom ≫ d → H.map σ ≫ w.hom = w.hom ≫ Φ →
    s ≫ d = 𝟙 _ → Φ ≫ d = d → s ≫ Φ = s → IsIso (Φ - 𝟙 _ + d ≫ s) →
    ∃ l : Y ⟶ X, l ≫ δ = 𝟙 _ ∧ σ ≫ δ = δ ∧ l ≫ σ = l ∧ IsIso (σ - 𝟙 _ + δ ≫ l) := by
  intro H w z hd hσ hs hi hl hsep
  obtain ⟨l,h⟩ := (bigJFixed_single_bijective f e).2 (z.hom ≫ s ≫ w.inv)
  change H.map l = _ at h
  have hw : H.map l ≫ w.hom = z.hom ≫ s := by
    rw [h, Category.assoc, Category.assoc, w.inv_hom_id, Category.comp_id]
  refine ⟨l, (bigJFixed_single_bijective f f).1 ?_, (bigJFixed_single_bijective e f).1 ?_,
    (bigJFixed_single_bijective f e).1 ?_, ?_⟩
  · change H.map _ = H.map _
    rw [← cancel_mono z.hom, H.map_comp, Category.assoc, hd, ← Category.assoc, hw,
      Category.assoc, hs, Category.comp_id, H.map_id, Category.id_comp]
  · change H.map _ = H.map _
    rw [← cancel_mono z.hom, H.map_comp, Category.assoc, hd, ← Category.assoc, hσ,
      Category.assoc, hi]
  · change H.map _ = H.map _
    rw [← cancel_mono w.hom, H.map_comp, Category.assoc, hσ, ← Category.assoc, hw,
      Category.assoc, hl]
  · let r := σ - 𝟙 _ + δ ≫ l
    have hr : H.map r ≫ w.hom = w.hom ≫ (Φ - 𝟙 _ + d ≫ s) := by
      unfold r
      rw [H.map_add, H.map_sub, H.map_id, H.map_comp, add_comp, sub_comp,
        Category.id_comp, hσ, Category.assoc, hw, ← Category.assoc (H.map δ), hd,
        Category.assoc, comp_add, comp_sub, Category.comp_id]
    have hr' : IsIso (H.map r ≫ w.hom) := hr.symm ▸ (inferInstance : IsIso (w.hom ≫ (Φ - 𝟙 _ + d ≫ s)))
    have : IsIso (H.map r) := IsIso.of_isIso_comp_right _ w.hom
    obtain ⟨k,hk⟩ := (bigJFixed_single_bijective e e).2 (inv (H.map r))
    change H.map k = _ at hk
    change IsIso r
    refine ⟨k, (bigJFixed_single_bijective e e).1 ?_, (bigJFixed_single_bijective e e).1 ?_⟩
    · change H.map _ = H.map _
      rw [H.map_comp, H.map_id, hk, IsIso.hom_inv_id]
    · change H.map _ = H.map _
      rw [H.map_comp, H.map_id, hk, IsIso.inv_hom_id]

end HodgeAtoms
