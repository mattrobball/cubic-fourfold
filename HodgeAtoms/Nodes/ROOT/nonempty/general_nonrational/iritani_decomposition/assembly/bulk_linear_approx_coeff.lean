module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.completion_discard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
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

/-- If a raw polynomial approximates a completion element at the level of a given curve and
bulk monomial, its tensor coefficient there equals the corresponding completed coefficient. -/
theorem coneBulkCoefficient_eq_tensorCoefficient_of_approx
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (c₀ : M) (mb : BulkIdx[d])
    (y : degreewiseBulkCoordinateCompletion data.quotData)
    (p : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d)
    (happrox : ∀ w : ℤ,
      (data.quotData.quotientTower w).limπ (coneBulkCoefficientLevel wt c₀ mb)
        (degreewiseCompletionComponent data.quotData
          (y - degreewiseCompletionCanonicalMap data.quotData p) w) = 0) :
    coneBulkCoefficient data c₀ mb y = coneTensorCoefficient (R := R) (S := S) (M := M) d c₀ mb p := by
  classical
  let f : ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d) →ₗ[R] S :=
    coneTensorCoefficient (R := R) (S := S) (M := M) d c₀ mb
  have hf : ∀ x ∈ data.J (coneBulkCoefficientLevel wt c₀ mb), f x = 0 :=
    coneTensorCoefficient_eq_zero_of_mem data c₀ mb
  have hdiff : degreewiseCompletionLevelLift data.quotData
      (coneBulkCoefficientLevel wt c₀ mb) f hf
      (y - degreewiseCompletionCanonicalMap data.quotData p) = 0 :=
    degreewiseCompletionLevelLift_eq_zero_of_forall_limπ data.quotData f hf
      (y - degreewiseCompletionCanonicalMap data.quotData p) happrox
  have hsub : degreewiseCompletionLevelLift data.quotData
      (coneBulkCoefficientLevel wt c₀ mb) f hf y -
      degreewiseCompletionLevelLift data.quotData
        (coneBulkCoefficientLevel wt c₀ mb) f hf
        (degreewiseCompletionCanonicalMap data.quotData p) = 0 := by
    rw [← map_sub]
    exact hdiff
  have heq := sub_eq_zero.mp hsub
  rw [coneBulkCoefficient_eq_levelLift]
  exact heq.trans <| degreewiseCompletionLevelLift_canonicalMap data.quotData
    (coneBulkCoefficientLevel wt c₀ mb) f hf p

end HodgeAtoms
