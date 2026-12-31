module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A Borel class pulls back to zero along a map from a space with trivial action when its localized
constant loop does. -/
theorem borelCohomologyRingPullback_eq_zero_of_localized {M Y : Type}
    [TopologicalSpace M] [MulAction ℂˣ M] [ContinuousSMul ℂˣ M]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (m : M), t • m = m) (f : C(M, Y))
    (hf : ∀ (t : ℂˣ) (m : M), f (t • m) = t • f m) (b : BorelCohomologyRing Y ℂ)
    (h : localizedBorelPullback (R := ℂ) f hf
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (Polynomial.C b : BorelLoopCohomologyRing Y ℂ)) = 0) :
    borelCohomologyRingPullback (R := ℂ) f hf b = 0 := by
  have h1 : borelLoopToRational M (borelLoopPullback (R := ℂ) f hf
      (Polynomial.C b : BorelLoopCohomologyRing Y ℂ)) = 0 := by
    rw [← localizedBorelPullback_borelLoopToRational, borelLoopToRational_apply]
    exact h
  have h2 : borelLoopPullback (R := ℂ) f hf (Polynomial.C b : BorelLoopCohomologyRing Y ℂ) = 0 :=
    borelLoopToRational_injective M htriv (h1.trans (map_zero _).symm)
  have h3 : (Polynomial.C (borelCohomologyRingPullback (R := ℂ) f hf b) :
      Polynomial (BorelCohomologyRing M ℂ)) = 0 := by
    rw [borelLoopPullback_apply] at h2
    exact (Polynomial.map_C (borelCohomologyRingPullback (R := ℂ) f hf).toRingHom).symm.trans h2
  exact Polynomial.C_eq_zero.mp h3

end HodgeAtoms
