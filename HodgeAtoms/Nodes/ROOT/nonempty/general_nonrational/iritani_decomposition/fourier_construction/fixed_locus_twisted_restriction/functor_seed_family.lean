module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_family_last
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_product_iso

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- An additive functor applied to a seed plus a sum of `n` objects is one sum of `n + 1`
objects, the seed last; a map out of the image which is the functor applied to a pair of a
map on the seed and a family of maps, followed by a further map, becomes the family of the
`n + 1` composites. -/
theorem bigJFixed_functor_seed_family {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (H : C ⥤ D) [H.Additive] {n : ℕ}
    {X₀ : C} {X : Fin n → C} {P : Fin (n + 1) → D}
    (c₀ : P (Fin.last n) ≅ H.obj X₀) (c : ∀ j : Fin n, P j.castSucc ≅ H.obj (X j)) :
    ∃ e : (⨁ P) ≅ H.obj (X₀ ⊞ ⨁ X),
      ∀ {T : C} {T' : D} (f₀ : X₀ ⟶ T) (f : ∀ j, X j ⟶ T) (g : H.obj T ⟶ T')
        (ψ : ∀ j, P j ⟶ T'),
        ψ (Fin.last n) = c₀.hom ≫ H.map f₀ ≫ g →
        (∀ j : Fin n, ψ j.castSucc = (c j).hom ≫ H.map (f j) ≫ g) →
        e.hom ≫ H.map (biprod.desc f₀ (biproduct.desc f)) ≫ g = biproduct.desc ψ := by
  obtain ⟨e', h0, hs⟩ := bigJFixed_seed_family_last (X := fun j => H.obj (X j)) c₀ c
  obtain ⟨e₂, hl, hr⟩ := bigJFixed_augmented_arm_iso H (Iso.refl (X₀ ⊞ ⨁ X))
  simp only [Iso.refl_hom, Category.comp_id] at hl hr
  let e₃ : (⨁ fun j => H.obj (X j)) ≅ H.obj (⨁ X) := (H.mapBiproduct X).symm
  have h₃ : ∀ j, biproduct.ι (fun j => H.obj (X j)) j ≫ e₃.hom = H.map (biproduct.ι X j) :=
    fun j => by
      change biproduct.ι (fun j => H.obj (X j)) j ≫ (H.mapBiproduct X).inv = _
      rw [Functor.mapBiproduct_inv]
      exact biproduct.ι_desc _ j
  refine ⟨e' ≪≫ biprod.mapIso (Iso.refl _) e₃ ≪≫ e₂, ?_⟩
  intro T T' f₀ f g ψ hψ₀ hψ
  apply biproduct.hom_ext'
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [biproduct.ι_desc, hψ₀]
    simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, Category.assoc]
    rw [reassoc_of% h0, biprod.inl_map_assoc, Category.id_comp, reassoc_of% hl,
      ← Functor.map_comp_assoc, biprod.inl_desc]
  · rw [biproduct.ι_desc, hψ]
    simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, Category.assoc]
    rw [reassoc_of% (hs j), biprod.inr_map_assoc, reassoc_of% (h₃ j), reassoc_of% hr,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, biprod.inr_desc,
      biproduct.ι_desc]

end HodgeAtoms.Stack
