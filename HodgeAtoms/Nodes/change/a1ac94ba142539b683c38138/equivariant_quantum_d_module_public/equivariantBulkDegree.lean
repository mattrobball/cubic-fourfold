module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public noncomputable section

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


/-- The degree `deg φ_i + 2k` of the class `φ_i λ^k`. -/
def equivariantBulkDegree {L : ℕ} (degree : Fin (L + 1) → ℕ) (a : Idx) : ℕ :=
  degree (equivariantBulkIndex L a).1 + 2 * (equivariantBulkIndex L a).2







section





end

end HodgeAtoms
