module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import Mathlib.Algebra.Category.ModuleCat.AB

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (d : {a : ℕ // 0 < a} → ℕ)

/-- The degree-`w` part of `H_T^*(Y; ℂ) ⊗ ℂ[b]`, with `b_a` of degree `2 - d_a`. -/
def borelBulkDegreePiece (w : ℤ) :
    Submodule ℂ (BorelCohomologyRing Y ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) :=
  FormalLoop.coefficientDegreePiece
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) d w

/-- The bulk filtration of `H_T^*(Y; ℂ) ⊗ ℂ[b]` by `H_T^*(Y; ℂ) ⊗ J_(n+1)`, where
`J_n = (b_1^n, …, b_n^n, b_(n+1), …)`. -/
def borelBulkFiltration (n : ℕ) :
    Submodule ℂ (BorelCohomologyRing Y ℂ ⊗[ℂ] ConeBulkSuperPoly ℂ d) :=
  FormalLoop.coefficientFiltration
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) d n

/-- The bulk filtration is descending. -/
theorem borelBulkFiltration_antitone : Antitone (borelBulkFiltration Y d) :=
  FormalLoop.coefficientFiltration_antitone
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) d

/-- The graded completion `H_T^*(Y; ℂ)[[b]]` in the bulk coordinates `b`: the direct sum over
total degrees of the inverse limits of `(H_T^*(Y; ℂ) ⊗ ℂ[b])_w` modulo the bulk filtration. For
`Y` a point it is the completed equivariant coefficient ring `H_T^*(pt; ℂ)[[b]]`. -/
@[blueprint "borel_bulk_completion"]
abbrev borelBulkCompletion : ModuleCat.{0} ℂ :=
  NativeFilteredGradedModuleCompletion.completion (borelBulkDegreePiece Y d)
    (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)

end HodgeAtoms.EquivariantLoop
