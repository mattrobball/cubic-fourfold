module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_product_coeff_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.api

/-! The coefficient of an even monomial in a linear combination of the bulk generators. -/

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

/-- The coefficient of the even monomial `e` in `∑ v α ⊗ τ^α`: the odd generators contribute to the
constant monomial, and an even generator to its own monomial. -/
@[blueprint "bulk_generator_sum_coefficient"]
theorem finsum_tmul_superEvenCoeffMap_bulkGenerator {Idx V : Type} [Finite Idx] (w : Idx → ℤ)
    [AddCommGroup V] [Module ℂ V] (v : Idx → V) (e : {α : Idx // Even (w α)} →₀ ℕ)
    [Decidable (e = 0)] [∀ α : {α : Idx // Even (w α)}, Decidable (e = Finsupp.single α 1)] :
    ∑ᶠ α, v α ⊗ₜ[ℂ] superEvenCoeffMap ℂ w e (bulkGenerator ℂ w α) =
      (if e = 0 then ∑ᶠ β : {α : Idx // Odd (w α)}, v β.val ⊗ₜ[ℂ]
        ExteriorAlgebra.ι ℂ (Finsupp.single β (1 : ℂ)) else 0) +
      ∑ᶠ α : {α : Idx // Even (w α)}, if e = Finsupp.single α 1 then
        v α.val ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ ({α : Idx // Odd (w α)} →₀ ℂ)) else 0 := by
  cases nonempty_fintype Idx
  have hodd (β : {α : Idx // Odd (w α)}) : superEvenCoeffMap ℂ w e (bulkGenerator ℂ w β.val) =
      if e = 0 then ExteriorAlgebra.ι ℂ (Finsupp.single β (1 : ℂ)) else 0 := by
    rw [superEvenCoeffMap_apply, bulkGenerator_def, dif_neg (Int.not_even_iff_odd.mpr β.2),
      LinearMap.rTensor_tmul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_one,
      TensorProduct.lid_tmul]
    by_cases h : e = 0
    · rw [ite_eq_left h, ite_eq_left h.symm, one_smul]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_smul]
  have heven (α : {α : Idx // Even (w α)}) : superEvenCoeffMap ℂ w e (bulkGenerator ℂ w α.val) =
      if e = Finsupp.single α 1 then 1 else 0 := by
    rw [superEvenCoeffMap_apply, bulkGenerator_def, dif_pos α.2,
      LinearMap.rTensor_tmul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X,
      TensorProduct.lid_tmul]
    by_cases h : e = Finsupp.single α 1
    · rw [ite_eq_left h, ite_eq_left h.symm, one_smul]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_smul]
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype (fun α => Odd (w α))]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Finset.sum_congr rfl fun β _ => by rw [hodd β]).trans ?_
    by_cases h : e = 0
    · simp only [ite_eq_left h]
      exact (finsum_eq_sum_of_fintype _).symm
    · simp only [ite_eq_right h, TensorProduct.tmul_zero, Finset.sum_const_zero]
  · refine Eq.trans ?_ (finsum_eq_sum_of_fintype _).symm
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun α => Int.not_odd_iff_even) _ _
      fun α => ?_
    refine (congrArg (fun z => v α.val ⊗ₜ[ℂ] z)
      (heven ⟨α.val, Int.not_odd_iff_even.mp α.2⟩)).trans ?_
    refine (apply_ite (fun z => v α.val ⊗ₜ[ℂ] z) _ _ _).trans ?_
    rw [TensorProduct.tmul_zero]
    rfl

end HodgeAtoms
