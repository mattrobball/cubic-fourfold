module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biprod_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biproduct_last_incl

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C]

/-- Move the last summand of the sum over the indices after the first into
the extra summand, compatibly with the maps to a fixed object. -/
theorem bigJFixed_extension_tail {n : ℕ} (Pi : Fin (n + 2) → C) {X : C} (mi : ∀ i, Pi i ⟶ X)
    {E : C} (e : E ⟶ X) :
    ∃ Θ : (⨁ fun j : Fin (n + 1) => Pi j.succ) ⊞ E ≅
        (⨁ fun j : Fin n => Pi j.succ.castSucc) ⊞ (Pi (Fin.last (n + 1)) ⊞ E),
      Θ.inv ≫ biprod.desc (biproduct.desc fun j : Fin (n + 1) => mi j.succ) e =
        biprod.desc (biproduct.desc fun j : Fin n => mi j.succ.castSucc)
          (biprod.desc (mi (Fin.last (n + 1))) e) := by
  obtain ⟨Ξ, a₁, a₂⟩ : ∃ Ξ : (⨁ fun j : Fin n => Pi j.succ.castSucc) ⊞ Pi (Fin.last (n + 1)) ≅
      ⨁ fun j : Fin (n + 1) => Pi j.succ,
      (∀ i : Fin n, biproduct.ι (fun j : Fin n => Pi j.succ.castSucc) i ≫ biprod.inl ≫ Ξ.hom =
        biproduct.ι (fun j : Fin (n + 1) => Pi j.succ) i.castSucc) ∧
      biprod.inr ≫ Ξ.hom = biproduct.ι (fun j : Fin (n + 1) => Pi j.succ) (Fin.last n) := by
    obtain ⟨Ξ, h₁, h₂, -, -⟩ := bigJFixed_biproduct_last_incl (fun j : Fin (n + 1) => Pi j.succ)
    exact ⟨Ξ, h₁, h₂⟩
  have A₁ := bigJFixed_biprod_assoc_inv_inl (⨁ fun j : Fin n => Pi j.succ.castSucc)
    (Pi (Fin.last (n + 1))) E
  have A₂ := bigJFixed_biprod_assoc_inv_mid (⨁ fun j : Fin n => Pi j.succ.castSucc)
    (Pi (Fin.last (n + 1))) E
  have A₃ := bigJFixed_biprod_assoc_inv_inr (⨁ fun j : Fin n => Pi j.succ.castSucc)
    (Pi (Fin.last (n + 1))) E
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (⨁ fun j : Fin (n + 1) => Pi j.succ) ⊞ E ≅
      (⨁ fun j : Fin n => Pi j.succ.castSucc) ⊞ (Pi (Fin.last (n + 1)) ⊞ E),
      Θ.inv = (biprod.associator _ _ _).inv ≫ biprod.map Ξ.hom (𝟙 E) :=
    ⟨biprod.mapIso Ξ.symm (Iso.refl E) ≪≫ biprod.associator _ _ _, rfl⟩
  refine ⟨Θ, ?_⟩
  rw [hΘ]
  refine biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i => ?_) (biprod.hom_ext' _ _ ?_ ?_)
  · rw [biprod.inl_desc, biproduct.ι_desc, Category.assoc, reassoc_of% A₁, biprod.inl_map_assoc,
      reassoc_of% (a₁ i), biprod.inl_desc]
    exact biproduct.ι_desc _ _
  · rw [biprod.inr_desc, biprod.inl_desc, Category.assoc, reassoc_of% A₂, biprod.inl_map_assoc,
      reassoc_of% a₂, biprod.inl_desc]
    exact biproduct.ι_desc _ _
  · rw [biprod.inr_desc, biprod.inr_desc, Category.assoc, reassoc_of% A₃, biprod.inr_map_assoc,
      Category.id_comp, biprod.inr_desc]

end HodgeAtoms.Stack
