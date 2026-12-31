module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient
import all HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Order.Completion

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Unfolding characterization of `GeometricBorelTangentCoefficient` as the
existence of an ample class, a homogeneous Borel basis, a perfect pairing,
geometric fundamental-solution correlators, and a polynomial input whose
tangent coefficient expands the given loop at infinity. -/
theorem geometricBorelTangentCoefficient_iff
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (d : effectiveNumericalCurveClasses Y.structureMap)
    (f : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    GeometricBorelTangentCoefficient Y d f ↔
      let Z := ComplexPoint Y.over
      let H := BorelCohomologyRing Z ℂ
      let D := effectiveNumericalCurveClasses Y.structureMap
      let A := Polynomial ℂ
      letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
      ∃ (ω : AmpleRealDivisorClass Y.scheme) (N : ℕ) (basis : Module.Basis (Fin N) A H)
        (degree : Fin N → ℕ) (pairing : H ≃ₗ[A] Module.Dual A H)
        (correlator : D → ℕ → List H → Module.Dual A H),
        (∃ j, basis j = 1) ∧ (∀ j q, q ≠ degree j → (basis j) q = 0) ∧
        GeometricBorelFundamentalSolutionInputs Y pairing correlator ∧
        letI := effectiveCurveAntidiagonal Y.structureMap ω
        let odd (i : Fin N) := decide (degree i % 2 = 1)
        let bulk (j : Fin N ×ₗ ℕ) := ((Polynomial.X : A) ^ (ofLex j).2) • basis (ofLex j).1
        let bulkOdd (j : Fin N ×ₗ ℕ) := odd (ofLex j).1
        ∃ (p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A)) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
          BorelLoopExpansionAtInfinity Z ℂ f
            (fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis odd p d m) := by
  unfold GeometricBorelTangentCoefficient
  exact Iff.rfl

end HodgeAtoms
