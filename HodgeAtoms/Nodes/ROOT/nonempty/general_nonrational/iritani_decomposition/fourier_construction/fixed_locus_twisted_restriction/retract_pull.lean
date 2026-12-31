module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- An additive functor carries a family of maps exhibiting a direct sum to such a family. -/
theorem bigJFixed_map_lift_isIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Preadditive C₁] [Preadditive C₂] [HasFiniteBiproducts C₁] [HasFiniteBiproducts C₂]
    (Fu : C₁ ⥤ C₂) [Fu.Additive] {n : ℕ} {K : C₁} {Z : Fin n → C₁} (p : ∀ k, K ⟶ Z k)
    (h : IsIso (biproduct.lift p)) :
    IsIso (biproduct.lift fun k => Fu.map (p k)) := by
  have key : (biproduct.lift fun k => Fu.map (p k)) =
      Fu.map (biproduct.lift p) ≫ (Fu.mapBiproduct Z).hom := by
    refine biproduct.hom_ext _ _ fun k => ?_
    rw [biproduct.lift_π, Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π,
      ← Fu.map_comp, biproduct.lift_π]
  rw [key]
  infer_instance

/-- **A coordinatewise retract, after an additive functor.** Let `pT` and `pK` exhibit `T'`
and `K'` as direct sums, and let `Fu` be an additive functor with an isomorphism
`c : Kb ≅ Fu K'`. Then `Kb` and `Fu T'` are direct sums of the images of the summands, with
the images of `pK` (after `c`) and `pT` as coordinates, and two maps between `Kb` and
`Fu T'` that are given on coordinates by the images of `Qr k` and `Qi k` are the direct
sums of these images. -/
theorem bigJFixed_retract_pull {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Preadditive C₁] [Preadditive C₂] [HasFiniteBiproducts C₁] [HasFiniteBiproducts C₂]
    (Fu : C₁ ⥤ C₂) [Fu.Additive] {n : ℕ} {T' K' : C₁} {N Z : Fin n → C₁}
    (pT : ∀ k, T' ⟶ N k) (pK : ∀ k, K' ⟶ Z k)
    (hT : IsIso (biproduct.lift pT)) (hK : IsIso (biproduct.lift pK))
    (Qr : ∀ k, Z k ⟶ N k) (Qi : ∀ k, N k ⟶ Z k) {Kb : C₂} (c : Kb ≅ Fu.obj K') :
    ∃ (σ : Kb ≅ ⨁ fun k => Fu.obj (Z k)) (τ : Fu.obj T' ≅ ⨁ fun k => Fu.obj (N k)),
      (∀ k, σ.hom ≫ biproduct.π _ k = c.hom ≫ Fu.map (pK k)) ∧
      (∀ k, τ.hom ≫ biproduct.π _ k = Fu.map (pT k)) ∧
      ∀ (mr : Kb ⟶ Fu.obj T') (mi : Fu.obj T' ⟶ Kb),
        (∀ k, mr ≫ Fu.map (pT k) = c.hom ≫ Fu.map (pK k ≫ Qr k)) →
        (∀ k, mi ≫ c.hom ≫ Fu.map (pK k) = Fu.map (pT k ≫ Qi k)) →
        mr ≫ τ.hom = σ.hom ≫ biproduct.map (fun k => Fu.map (Qr k)) ∧
        mi ≫ σ.hom = τ.hom ≫ biproduct.map (fun k => Fu.map (Qi k)) := by
  have iT := bigJFixed_map_lift_isIso Fu pT hT
  have iK := bigJFixed_map_lift_isIso Fu pK hK
  let σ : Kb ≅ ⨁ fun k => Fu.obj (Z k) := c ≪≫ asIso (biproduct.lift fun k => Fu.map (pK k))
  let τ : Fu.obj T' ≅ ⨁ fun k => Fu.obj (N k) := asIso (biproduct.lift fun k => Fu.map (pT k))
  have hσ : ∀ k, σ.hom ≫ biproduct.π _ k = c.hom ≫ Fu.map (pK k) := fun k => by
    simp only [σ, Iso.trans_hom, asIso_hom, Category.assoc, biproduct.lift_π]
  have hτ : ∀ k, τ.hom ≫ biproduct.π _ k = Fu.map (pT k) := fun k => by
    simp only [τ, asIso_hom, biproduct.lift_π]
  refine ⟨σ, τ, hσ, hτ, fun mr mi hr hi => ⟨?_, ?_⟩⟩
  · refine biproduct.hom_ext _ _ fun k => ?_
    rw [Category.assoc, hτ k, hr k, Category.assoc, biproduct.map_π, ← Category.assoc, hσ k,
      Category.assoc, ← Fu.map_comp]
  · refine biproduct.hom_ext _ _ fun k => ?_
    rw [Category.assoc, hσ k, hi k, Category.assoc, biproduct.map_π, ← Category.assoc, hτ k,
      ← Fu.map_comp]

end HodgeAtoms.Stack
