module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api

public section

namespace HodgeAtoms

/-- The Borel cohomology ring of a nonempty space is not zero. -/
theorem borelCohomologyRing_nontrivial (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [Nonempty Y] : Nontrivial (BorelCohomologyRing Y ℂ) := by
  refine ⟨1, 0, fun h => ?_⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h0 : (borelApproximation Y 0).singularCohomologyZeroOne (k := ℂ) = 0 := by
    rw [← borelCohomologyGRing_one ℂ Y]
    have h1 := DFunLike.congr_fun h 0
    rw [DirectSum.one_def, DirectSum.of_eq_same, DirectSum.zero_apply] at h1
    exact h1
  let v : Units.nonZeroSubMul ℂ (Fin (0 + 1) → ℂ) :=
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  let x : borelApproximation Y 0 := Quotient.mk _ (v, y)
  have h2 := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ) x
  rw [h0, map_zero] at h2
  exact zero_ne_one h2

end HodgeAtoms
