module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

variable {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
  {GS : ℤ → Submodule R S}
  {M : Type} [AddCommMonoid M]
  {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}

/-- The defining equation for the positive bulk order. -/
@[simp] theorem coneBulkOrder_def (mb : BulkIndex[d]) :
    coneBulkOrder mb =
      mb.1.sum (fun a m => a.1.1 * m) + ∑ a ∈ mb.2, a.1.1 := by
  rfl

/-- Membership in the positive cone-bulk ideal set is vanishing of all cone-bulk
coefficients of order below the level. -/
@[simp] theorem mem_coneBulkPositiveSet_iff
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (energy : M →+ ℕ) (p : ℕ)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    x ∈ coneBulkPositiveSet data energy p ↔
      ∀ (c : M) (mb : BulkIndex[d]),
        energy c + coneBulkOrder mb < p → coneBulkCoefficient data c mb x = 0 := by
  rfl

/-- Membership in the n-th native level is vanishing of all homogeneous components
after projection to the level-n quotient. -/
@[simp] theorem mem_coneBulkNativeLevel_iff
    (data : ConeBulkCompletionData R S GS M degM wt d) (n : ℕ)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    x ∈ coneBulkNativeLevel data n ↔
      ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData x w) = 0 := by
  rfl

end HodgeAtoms
