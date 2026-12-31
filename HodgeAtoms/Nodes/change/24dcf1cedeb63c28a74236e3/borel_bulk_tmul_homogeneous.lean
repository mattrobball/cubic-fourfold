module
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_parity_sign

public section

open HodgeAtoms CategoryTheory

namespace HodgeAtoms.EquivariantLoop
open scoped TensorProduct

variable {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
  [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
  [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]
  (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ] BorelCohomologyRing Y₃ ℂ)
  (d : ℕ+ → ℕ) (A : BorelCohomologyRing Y₁ ℂ) (l : ℕ)
  (b : borelCohomology (ModuleCat.of ℂ ℂ) Y₂ l) (r : ℤ) (p q : ConeBulkSuperPoly ℂ d)

/-- The Koszul rule on a pure tensor with homogeneous bulk factor and a second pure tensor with
homogeneous Borel factor. -/
theorem borelBulkBilinear_tmul_homogeneous
    (hp : p ∈ (coneBulkSuperGrading ℂ d).piece r) : borelBulkBilinear h d
    (A ⊗ₜ[ℂ] p)
    (DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y₂ n : Type)) l b ⊗ₜ[ℂ] q) =
    (if (r : ZMod 2) = 1 then (-1 : ℂ) ^ l else 1) •
      (h A
         (DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y₂ n : Type)) l b) ⊗ₜ[ℂ] (p * q)) := by
  classical
  have hp' := coneBulkSuperParityMap_of_mem ℂ d r p hp
  have hhalf : (2⁻¹ : ℂ) • (p + p) = p := by
    rw [← two_smul ℂ p, smul_smul]
    norm_num
  let B : BorelCohomologyRing Y₂ ℂ :=
    DirectSum.lof ℂ ℕ (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y₂ n : Type)) l b
  have hsign : borelDegreeSign Y₂ B = ((-1 : ℂ) ^ l) • B := borelDegreeSign_lof Y₂ l b
  change borelBulkBilinear h d (A ⊗ₜ[ℂ] p) (B ⊗ₜ[ℂ] q) =
    (if (r : ZMod 2) = 1 then (-1 : ℂ) ^ l else 1) • (h A B ⊗ₜ[ℂ] (p * q))
  rw [borelBulkBilinear_tmul h d A B p q, hsign]
  by_cases hodd : (r : ZMod 2) = 1
  · rw [ite_eq_left hodd] at hp' ⊢
    rw [hp']
    simp only [add_neg_cancel, smul_zero, zero_mul, TensorProduct.tmul_zero, zero_add,
      sub_neg_eq_add, hhalf, map_smul]
    exact (TensorProduct.smul_tmul' ((-1 : ℂ) ^ l) (h A B) (p * q)).symm
  · rw [ite_eq_right hodd] at hp' ⊢
    rw [hp']
    simp only [sub_self, smul_zero, zero_mul, TensorProduct.tmul_zero, add_zero, hhalf, one_smul]

end HodgeAtoms.EquivariantLoop
