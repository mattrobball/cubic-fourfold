module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack

/-- A comparison of the two tensor pushforwards compatible with the projection
maps and traces intertwines the obstruction arrows, provided the differentials
and cotangent comparisons agree after pullback. -/
theorem traceTensorComparison_contraction
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [BraidedCategory C]
    [MonoidalCategory D] [BraidedCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (q : C ⥤ E) (p : D ⥤ E)
    {A H V W : C} {A' K V' W' : D} (B : E)
    (d : A ⟶ W) (d' : A' ⟶ W') (c : V ⟶ W) (c' : V' ⟶ W')
    [IsIso c] [IsIso c']
    (i : A' ≅ F.obj A) (l : F.obj W ⟶ W') (m : F.obj V ⟶ V')
    (hd : i.hom ≫ F.map d ≫ l = d') (hc : F.map c ≫ l = m ≫ c')
    (γ : q.obj H ⊗ B ⟶ q.obj (H ⊗ V)) (γ' : p.obj K ⊗ B ⟶ p.obj (K ⊗ V'))
    [IsIso γ] [IsIso γ']
    (t : q.obj H ⟶ 𝟙_ E) (s : p.obj K ⟶ 𝟙_ E)
    (b : q.obj H ⟶ p.obj K) (ht : b ≫ s = t)
    (δ : ∀ Z : C, q.obj (H ⊗ Z) ⟶ p.obj (K ⊗ F.obj Z))
    (nat : ∀ {Z Z' : C} (f : Z ⟶ Z'),
      q.map (H ◁ f) ≫ δ Z' = δ Z ≫ p.map (K ◁ F.map f))
    (proj : γ ≫ δ V ≫ p.map (K ◁ m) = (b ▷ B) ≫ γ')
    (hδ : IsIso (δ A)) :
    ∃ j : q.obj (A ⊗ H) ≅ p.obj (A' ⊗ K),
      j.hom ≫ p.map ((β_ A' K).hom ≫ K ◁ (d' ≫ inv c')) ≫
        inv γ' ≫ (s ▷ B) ≫ (λ_ B).hom =
      q.map ((β_ A H).hom ≫ H ◁ (d ≫ inv c)) ≫ inv γ ≫ (t ▷ B) ≫ (λ_ B).hom := by
  have hdc : i.inv ≫ d' ≫ inv c' = F.map (d ≫ inv c) ≫ m := by
    apply (cancel_mono c').mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      ← hd, Iso.inv_hom_id_assoc, Category.assoc, ← hc, ← F.map_comp_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hγ : δ V ≫ p.map (K ◁ m) ≫ inv γ' ≫ (s ▷ B) ≫ (λ_ B).hom =
      inv γ ≫ (t ▷ B) ≫ (λ_ B).hom := by
    apply (cancel_epi γ).mp
    rw [IsIso.hom_inv_id_assoc]
    rw [← Category.assoc (δ V) (p.map _), ← Category.assoc γ, proj,
      Category.assoc, IsIso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ht]
  refine ⟨q.mapIso (β_ A H) ≪≫ asIso (δ A) ≪≫
    p.mapIso (whiskerLeftIso K i.symm ≪≫ (β_ A' K).symm), ?_⟩
  change (q.map (β_ A H).hom ≫ δ A ≫ p.map (K ◁ i.inv ≫ (β_ A' K).inv)) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← p.map_comp_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp, hdc, whiskerLeft_comp, p.map_comp_assoc,
    ← Category.assoc (δ A), ← nat, Category.assoc (q.map (H ◁ _)), hγ, q.map_comp_assoc]

end HodgeAtoms.Stack
