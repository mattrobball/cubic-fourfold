module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import Mathlib.LinearAlgebra.SpecialLinearGroup

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Identify the ordinary coefficients over ℂ by extending the native
rational descendant integrals multilinearly in every marked insertion. -/
@[blueprint "ordinary_fundamental_solution_inputs"]
def OrdinaryFundamentalSolutionInputs (Y : SmoothProjectiveComplexVariety) :=
  let Z := ComplexPoint Y.over
  let H := OrdinaryCohomologyRing Z ℂ
  let Hq := OrdinaryCohomologyRing Z ℚ
  let D := effectiveNumericalCurveClasses Y.structureMap
  let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology (TopCat.of Z))
  fun (pairing : H ≃ₗ[ℂ] Module.Dual ℂ H) (correlator : D → ℕ → List H → Module.Dual ℂ H) =>
    (∀ x y : Hq,
      pairing (change x) (change y) = ((descendantCorrelators Y 3 (fun _ => 0)).2 0 ![x, y, 1] : ℚ)) ∧
    (∀ (d : D) (k n : ℕ),
      ∃ B : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => H) (Module.Dual ℂ H),
        ∀ xs : Fin n → H, B xs = correlator d k (List.ofFn xs)) ∧
    ∀ (d : D) (k : ℕ) (xs : List Hq) (b : Hq),
      let marks := xs ++ [b]
      let powers (i : Fin marks.length) := if i.val = xs.length then k else 0
      correlator d k (xs.map change) (change b) =
        ((descendantCorrelators Y marks.length powers).2 d marks.get : ℚ)

end HodgeAtoms
