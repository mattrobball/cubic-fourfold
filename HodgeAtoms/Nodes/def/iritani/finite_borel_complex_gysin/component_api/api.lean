module

public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import all HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin

public noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The codimension-one finite Borel Gysin pushforward sends a homogeneous
Borel component of degree `k` to components of degree `k + 2` only. -/
theorem finiteBorelComplexGysin_component_eq_zero
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y (d + 1))
    (k j : ℕ) (hj : j ≠ k + 2)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) D k) :
    ((finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hY)
      (DirectSum.lof ℂ ℕ _ k a)) j = 0 := by
  unfold finiteBorelComplexGysin
  rw [DirectSum.toModule_lof]
  change ((DirectSum.lof ℂ ℕ (fun t => borelCohomology (ModuleCat.of ℂ ℂ) Y t)
    (k + 2 * (d + 1 - d))) _) j = 0
  rw [DirectSum.lof_eq_of, DirectSum.of_apply,
    dif_neg (show k + 2 * (d + 1 - d) ≠ j by omega)]

end HodgeAtoms
