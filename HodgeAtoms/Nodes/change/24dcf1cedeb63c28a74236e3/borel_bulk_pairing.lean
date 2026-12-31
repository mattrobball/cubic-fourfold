module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_poincare_pairing
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.api
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

variable (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)

/-- The pushforward to a point of a homogeneous class is homogeneous, of degree lowered by twice
the complex dimension, or zero. -/
theorem borelPushforwardToPoint_lof (j : ℕ) (t : borelCohomology (ModuleCat.of ℂ ℂ) Y j) :
    borelPushforwardToPoint m hY (DirectSum.lof ℂ ℕ
        (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) j t) = 0 ∨
      ∃ (n : ℕ) (_ : (n : ℤ) = j + -(2 * m))
        (e : borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} n),
        borelPushforwardToPoint m hY (DirectSum.lof ℂ ℕ
          (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) j t) =
          DirectSum.lof ℂ ℕ
            (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} k : Type)) n e := by
  rw [borelPushforwardToPoint, finiteBorelComplexFibreIntegration_def, DirectSum.toModule_lof]
  split_ifs with h
  · exact Or.inr ⟨j - 2 * (m - 0), by omega, _, LinearMap.comp_apply _ _ _⟩
  · exact Or.inl rfl



end HodgeAtoms.EquivariantLoop
