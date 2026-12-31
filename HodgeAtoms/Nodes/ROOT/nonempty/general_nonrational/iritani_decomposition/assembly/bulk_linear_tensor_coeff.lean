module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_raw_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import Mathlib.Tactic

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- For a fixed curve class and bulk monomial, the cone-tensor coefficient after a bulk linear
substitution is a finite linear combination of cone-tensor coefficient functionals of the input. -/
theorem coneTensorCoefficient_tensorMap_finite
    {S : Type} [CommRing S] [Algebra ℂ S]
    {M : Type} [AddCommMonoid M] {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (φ : Bulk[d] →ₐ[ℂ] Bulk[d])
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    (c₀ : M) (mb : BulkIdx[d]) :
    ∃ (Sset : Finset (BulkIdx[d])) (c : BulkIdx[d] → ℂ),
      ∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] Bulk[d],
        coneTensorCoefficient (R := ℂ) (S := S) (M := M) d c₀ mb
            (Algebra.TensorProduct.map
              (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p) =
          ∑ mb' ∈ Sset, c mb' •
            coneTensorCoefficient (R := ℂ) (S := S) (M := M) d c₀ mb' p := by
  classical
  obtain ⟨Sset, coeff, hcoeff⟩ :=
    bulkLinearSubstitution_coeff_finite j hj Mmat hM φ hφ mb
  refine ⟨Sset, coeff, fun p => ?_⟩
  induction p using TensorProduct.inductionOn with
  | add p q hp hq =>
      simp only [map_add, smul_add, Finset.sum_add_distrib]
      rw [hp, hq]
  | tmul t b =>
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, map_add, smul_add, Finset.sum_add_distrib]
          rw [h₁, h₂]
      | tmul s m =>
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          simp_rw [coneTensorCoefficient_tmul]
          rw [hcoeff b, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => (smul_smul (coeff i) _ _).symm

end HodgeAtoms
