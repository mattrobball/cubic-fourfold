module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_product_coeff_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term.lcoeff_zero_prod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- The zero even-coefficient of a bulk generator: it vanishes on an even-weight generator
and is the exterior generator on an odd-weight generator. -/
theorem superEvenCoeffMap_zero_bulkGenerator {ι : Type} (w : ι → ℤ) (α : ι) :
    superEvenCoeffMap ℂ w 0 (bulkGenerator ℂ w α) =
      if h : Even (w α) then 0 else
        ExteriorAlgebra.ι ℂ (Finsupp.single ⟨α, Int.not_even_iff_odd.mp h⟩ (1 : ℂ)) := by
  classical
  rw [superEvenCoeffMap_apply]
  rw [bulkGenerator]
  split_ifs with h
  · rw [LinearMap.rTensor_tmul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_zero_X,
      TensorProduct.lid_tmul, zero_smul]
  · rw [LinearMap.rTensor_tmul, MvPolynomial.lcoeff_apply, TensorProduct.lid_tmul]
    have h1 : ((1 : MvPolynomial {α : ι // Even (w α)} ℂ).coeff (0 : {α : ι // Even (w α)} →₀ ℕ)) = 1 := by
      rw [MvPolynomial.coeff_one]
      exact ite_eq_left rfl
    rw [h1, one_smul]

/-- The zero even-coefficient of a linear combination of bulk generators is the same linear
combination of the odd exterior generators only. -/
theorem superEvenCoeffMap_zero_finsum_bulkGenerator {ι : Type} [Finite ι] (w : ι → ℤ)
    (c : ι → ℂ) :
    superEvenCoeffMap ℂ w 0 (∑ᶠ α : ι, c α • bulkGenerator ℂ w α) =
      ∑ᶠ α : ι, if h : Odd (w α) then
        c α • ExteriorAlgebra.ι ℂ (Finsupp.single ⟨α, h⟩ (1 : ℂ)) else 0 := by
  classical
  have hι : Fintype ι := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, superEvenCoeffMap_zero_bulkGenerator]
  by_cases h : Odd (w α)
  · have hE : ¬ Even (w α) := Int.not_even_iff_odd.mpr h
    rw [dite_eq_right hE, dite_eq_left h]
  · have hE : Even (w α) := Int.not_odd_iff_even.mp h
    rw [dite_eq_left hE, dite_eq_right h, smul_zero]

/-- The zero even-coefficient of a product of linear combinations of bulk generators is the
product of the induced odd exterior forms. -/
theorem superEvenCoeffMap_zero_prod_linear {ι J : Type} [Finite ι] (w : ι → ℤ)
    (c : J → ι → ℂ) (ℓ : List J) :
    superEvenCoeffMap ℂ w 0
        ((ℓ.map (fun j => ∑ᶠ α : ι, c j α • bulkGenerator ℂ w α)).prod) =
      (ℓ.map (fun j => ∑ᶠ α : ι, if h : Odd (w α) then
        c j α • ExteriorAlgebra.ι ℂ (Finsupp.single ⟨α, h⟩ (1 : ℂ)) else 0)).prod := by
  rw [superEvenCoeffMap_apply, lcoeff_zero_rTensor_list_prod]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← superEvenCoeffMap_apply]
  exact superEvenCoeffMap_zero_finsum_bulkGenerator w (c j)

end HodgeAtoms
