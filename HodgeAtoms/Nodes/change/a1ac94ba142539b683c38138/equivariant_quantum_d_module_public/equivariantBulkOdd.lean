module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
public import Mathlib.Algebra.Ring.BooleanRing

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Idx" => {a : ℕ // 0 < a}



/-- The parity of the class `φ_i λ^k` and of its coordinate. -/
def equivariantBulkOdd {L : ℕ} (degree : Fin (L + 1) → ℕ) (a : Idx) : Bool :=
  decide (Odd (equivariantBulkDegree degree a))

/-- The bulk oddness of a coordinate is the decidability of the oddness of its degree. -/
theorem equivariantBulkOdd_apply {L : ℕ} (degree : Fin (L + 1) → ℕ) (a : Idx) :
    equivariantBulkOdd degree a = decide (Odd (equivariantBulkDegree degree a)) := by rfl






section





end

end HodgeAtoms
