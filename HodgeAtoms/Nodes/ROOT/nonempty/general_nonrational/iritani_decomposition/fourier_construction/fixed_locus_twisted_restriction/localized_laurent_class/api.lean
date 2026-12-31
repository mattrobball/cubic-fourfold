module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import Mathlib.Algebra.Polynomial.Laurent

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Unfolding equation for `IsLocalizedLaurentClass`: `y` is the image of `x` under an algebra
homomorphism over `ℂ` sending `λ` to the equivariant parameter and `H^*(F; ℂ)` by the usual
embedding. -/
theorem isLocalizedLaurentClass_def (F : Type) [TopologicalSpace F]
    (x : LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    IsLocalizedLaurentClass F x =
      fun y => ∃ h : (LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[ℂ]
          LocalizedBorelLoopCohomology F ℂ,
        h (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
          localizedLambda F ∧
        (∀ b, h (1 ⊗ₜ[ℂ] b) = embedOrdinaryToLocalized F b) ∧ h x = y := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  rfl

end HodgeAtoms
