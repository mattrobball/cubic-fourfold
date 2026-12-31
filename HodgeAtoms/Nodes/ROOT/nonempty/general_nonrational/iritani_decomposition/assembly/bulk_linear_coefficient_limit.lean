module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_structure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_scalar_span

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- A graded linear change of bulk variables with uniform truncation control
preserves coefficient limits with values in any complex submodule of the scalar algebra. -/
theorem bulkLinearLift_coefficientLimit
    {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {φ : Bulk[d] →ₐ[ℂ] Bulk[d]}
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) =
        bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    {Lhom : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData}
    (hcanon : ∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] Bulk[d],
      Lhom (degreewiseCompletionCanonicalMap data.quotData p) =
        degreewiseCompletionCanonicalMap data.quotData
          (Algebra.TensorProduct.map
            (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p))
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion data.quotData,
      (∀ w : ℤ, (data.quotData.quotientTower w).limπ m
        (degreewiseCompletionComponent data.quotData x w) = 0) →
      ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData (Lhom x) w) = 0)
    {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (S₀ : Submodule ℂ S) {x y : A} (hy : e y = Lhom (e x))
    (hx : IsConeBulkCoefficientLimit data e S₀ x) :
    IsConeBulkCoefficientLimit data e S₀ y := by
  rw [isConeBulkCoefficientLimit_iff_degreewiseLimitIn] at hx ⊢
  rw [hy]
  refine degreewiseLimitIn_map_completion data Lhom
    (Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ)
    hcanon hcontrol ?_ _ ?_ (e x) hx
  · intro w u hu
    exact bulkLinearRawMap_graded data (hj := hj) hM φ hφ w hu
  · intro u hu
    exact bulkRawMap_coefficient_mem S₀ φ hu

end HodgeAtoms
