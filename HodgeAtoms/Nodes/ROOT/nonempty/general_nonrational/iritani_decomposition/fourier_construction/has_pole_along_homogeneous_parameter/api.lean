module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Unfolding equivalence for `HasPoleAlongHomogeneousParameter`: a class has a pole
along `ℓ` when it admits a homogeneous fraction representation and every such
representation has denominator divisible by `ℓ`. -/
theorem hasPoleAlongHomogeneousParameter_iff
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (ℓ : MvPolynomial Bool ℂ) (w : LocalizedBorelLoopCohomology Y ℂ) :
    HasPoleAlongHomogeneousParameter Y ℓ w ↔
      (∃ (s : ↥(Submonoid.closure
            {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
          (p : BorelLoopCohomologyRing Y ℂ),
          w = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p) ∧
        ∀ (s : ↥(Submonoid.closure
              {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
          (p : BorelLoopCohomologyRing Y ℂ),
          w = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p → ℓ ∣ s.val := by
  rfl

end HodgeAtoms
