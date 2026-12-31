module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_triangle
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D]

variable [Preadditive C] [HasBinaryBiproducts C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasBinaryBiproducts D]

/-- Enlarge the middle and last terms of a difference triangle by a pulled back summand. -/
theorem Stack.bigJFixed_augmented_difference [IsTriangulated D] (L : C ⥤ D) [L.Additive]
    {A M E : C} (i : A ⊞ M ≅ E) {B G : D} (x y : B ⟶ L.obj A) (v : B ⟶ G)
    (h : ∃ (z : L.obj A ⟶ G) (δ : G ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk (x - y) z δ ∈ distTriang D ∧ y ≫ z = v) :
    ∃ (z : L.obj E ⟶ G ⊞ L.obj M) (δ : G ⊞ L.obj M ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk (x ≫ L.map (biprod.inl ≫ i.hom) - y ≫ L.map (biprod.inl ≫ i.hom)) z δ ∈
        distTriang D ∧ (y ≫ L.map (biprod.inl ≫ i.hom)) ≫ z = v ≫ biprod.inl := by
  obtain ⟨z,δ,hz,hv⟩ := h
  let e : L.obj A ⊞ L.obj M ≅ L.obj E :=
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
  have he : biprod.inl ≫ e.hom = L.map (biprod.inl ≫ i.hom) := biprod.inl_desc _ _
  have ht := bigJFixed_augmented_triangle hz (Iso.refl (G ⊞ L.obj M))
  rw [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp] at ht
  refine ⟨e.inv ≫ biprod.map z (𝟙 _), biprod.fst ≫ δ, ?_, ?_⟩
  · refine isomorphic_distinguished _ ht _ (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_)
    · simp [Category.assoc,← he,Preadditive.sub_comp]
    · simp
    · simp
  · rw [← he, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, biprod.inl_map,
      ← Category.assoc, hv]
end HodgeAtoms
