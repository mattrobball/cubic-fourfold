module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms
open BlowupCoefficientRings

/-- The generators of a presented Laurent cone completion supercommute,
with the sign determined by the two assigned bulk degrees. -/
theorem LaurentConeBulkCoordinatesOn.generator_supercommute
    {degA : ℤ} {laur : LaurentGradedCompletionData ℂ 2 degA}
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    {data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d}
    {A : AlgCat.{0} ℂ} (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1
      laur.2.1 laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b) :
    ∀ k l, b k * b l =
      (if Odd (d k) ∧ Odd (d l) then (-1 : ℂ) else 1) • (b l * b k) := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro k l
  have hn : natBulkGenerator ℂ d k * natBulkGenerator ℂ d l =
      (if Odd (d k) ∧ Odd (d l) then (-1 : ℂ) else 1) •
        (natBulkGenerator ℂ d l * natBulkGenerator ℂ d k) := by
    rcases Nat.even_or_odd (d k) with hk | hk <;> rcases Nat.even_or_odd (d l) with hl | hl
    · rw [ite_eq_right (fun h => Nat.not_odd_iff_even.mpr hk h.1), one_smul,
        natBulkGenerator_of_even ℂ d k hk, natBulkGenerator_of_even ℂ d l hl,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm (MvPolynomial.X _)]
    · rw [ite_eq_right (fun h => Nat.not_odd_iff_even.mpr hk h.1), one_smul,
        natBulkGenerator_of_even ℂ d k hk, natBulkGenerator_of_odd ℂ d l hl,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mul_one, one_mul]
    · rw [ite_eq_right (fun h => Nat.not_odd_iff_even.mpr hl h.2), one_smul,
        natBulkGenerator_of_odd ℂ d k hk, natBulkGenerator_of_even ℂ d l hl,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, one_mul, mul_one]
    · rw [ite_eq_left ⟨hk, hl⟩, natBulkGenerator_of_odd ℂ d k hk, natBulkGenerator_of_odd ℂ d l hl,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ← TensorProduct.tmul_smul, neg_one_smul]
      exact congrArg _ (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _))
  have hb := (LaurentConeBulkCoordinatesOn.curve_and_bulk hA hcoords).2
  apply (eqToIso hA).toAlgEquiv.injective
  rw [map_mul, map_smul, map_mul, hb, hb, ← map_mul, ← map_mul, ← map_smul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hn,
    TensorProduct.tmul_smul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul]

end HodgeAtoms
