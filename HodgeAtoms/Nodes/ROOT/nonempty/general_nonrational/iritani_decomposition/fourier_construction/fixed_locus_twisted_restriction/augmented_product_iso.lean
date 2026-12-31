module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- Pull the splitting of one arm through an additive functor. -/
theorem bigJFixed_augmented_arm_iso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (L : C ⥤ D) [L.Additive] {E₁ E₂ E : C} (i : E₁ ⊞ E₂ ≅ E) :
    ∃ e : L.obj E₁ ⊞ L.obj E₂ ≅ L.obj E,
      biprod.inl ≫ e.hom = L.map (biprod.inl ≫ i.hom) ∧
      biprod.inr ≫ e.hom = L.map (biprod.inr ≫ i.hom) := by
  let e : L.obj E₁ ⊞ L.obj E₂ ≅ L.obj E :=
    { hom := biprod.desc (L.map (biprod.inl ≫ i.hom)) (L.map (biprod.inr ≫ i.hom))
      inv := biprod.lift (L.map (i.inv ≫ biprod.fst)) (L.map (i.inv ≫ biprod.snd))
      hom_inv_id := by
        ext <;> simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc,
          biprod.lift_fst, biprod.lift_snd, Category.comp_id, biprod.inl_fst, biprod.inl_snd,
          biprod.inr_fst, biprod.inr_snd, ← L.map_comp, Iso.hom_inv_id_assoc, L.map_id, L.map_zero]
      inv_hom_id := by
        rw [biprod.lift_desc, ← L.map_comp, ← L.map_comp, ← L.map_add]
        have : (i.inv ≫ biprod.fst) ≫ biprod.inl ≫ i.hom + (i.inv ≫ biprod.snd) ≫ biprod.inr ≫ i.hom =
            𝟙 E := by
          rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc biprod.fst,
            ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total, Category.id_comp,
            Iso.inv_hom_id]
        rw [this, L.map_id] }
  exact ⟨e,biprod.inl_desc _ _,biprod.inr_desc _ _⟩

/-- Regroup the two summands on each factor of a product, tracking both components
of a map from the product. -/
theorem bigJFixed_augmented_product_iso {X Y D : Type*} [Category* X] [Category* Y] [Category* D]
    [Preadditive X] [Preadditive Y] [Preadditive D]
    [HasBinaryBiproducts X] [HasBinaryBiproducts Y] [HasBinaryBiproducts D]
    (L : X ⥤ D) (R : Y ⥤ D) [L.Additive] [R.Additive]
    {V M E A : X} {W N F B : Y} {G C : D} (k : V ⊞ M ≅ E) (l : W ⊞ N ≅ F)
    (s : L.obj E ⊞ R.obj F ≅ G) (e : E ⟶ A) (f : F ⟶ B)
    (a : L.obj A ⟶ C) (b : R.obj B ⟶ C) (p : G ⟶ C)
    (h : s.hom ≫ p = biprod.desc (L.map e ≫ a) (R.map f ≫ b)) :
    ∃ i : (L.obj V ⊞ R.obj W) ⊞ (L.obj M ⊞ R.obj N) ≅ G,
      biprod.inl ≫ i.hom ≫ p = biprod.desc (L.map (biprod.inl ≫ k.hom ≫ e) ≫ a)
        (R.map (biprod.inl ≫ l.hom ≫ f) ≫ b) ∧
      biprod.inr ≫ i.hom ≫ p = biprod.desc (L.map (biprod.inr ≫ k.hom ≫ e) ≫ a)
        (R.map (biprod.inr ≫ l.hom ≫ f) ≫ b) := by
  let t : (L.obj V ⊞ R.obj W) ⊞ (L.obj M ⊞ R.obj N) ≅
      (L.obj V ⊞ L.obj M) ⊞ (R.obj W ⊞ R.obj N) :=
    { hom := biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr)
      inv := biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr)
      hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp
      inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp }
  obtain ⟨m,ml,mr⟩ := bigJFixed_augmented_arm_iso L k
  obtain ⟨n,nl,nr⟩ := bigJFixed_augmented_arm_iso R l
  refine ⟨t ≪≫ biprod.mapIso m n ≪≫ s, ?_, ?_⟩ <;>
    apply biprod.hom_ext' <;> simp [t,h,reassoc_of% ml,reassoc_of% mr,reassoc_of% nl,reassoc_of% nr]
end HodgeAtoms.Stack
