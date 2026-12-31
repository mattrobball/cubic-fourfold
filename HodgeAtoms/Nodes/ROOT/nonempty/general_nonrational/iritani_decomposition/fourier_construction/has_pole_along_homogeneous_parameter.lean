module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology

public section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

/-- An element `w` of the homogeneously localized Borel loop cohomology
`H^*_{T×ℂˣ}(Y; ℂ)_loc` has a pole along the homogeneous parameter `ℓ`
(a polynomial in `λ` and `z`, both of degree two) if it admits a fraction
representation `w = p / s` with `p` a polynomial Borel loop class and `s` a
nonzero homogeneous denominator, and every such representation has `ℓ`
dividing the denominator `s`. Thus a pole along `ℓ` is exactly the failure
of `w` to be representable with a denominator prime to `ℓ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter"]
def HasPoleAlongHomogeneousParameter (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (ℓ : MvPolynomial Bool ℂ) (w : LocalizedBorelLoopCohomology Y ℂ) : Prop :=
  (∃ (s : ↥(Submonoid.closure
        {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
      (p : BorelLoopCohomologyRing Y ℂ),
      w = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p) ∧
    ∀ (s : ↥(Submonoid.closure
        {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}))
      (p : BorelLoopCohomologyRing Y ℂ),
      w = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p → ℓ ∣ s.val

end HodgeAtoms
