module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import Mathlib.Algebra.Polynomial.Laurent

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The class `y` in the localized equivariant cohomology of a space `F` with trivial action is the
image of `x ∈ ℂ[λ, λ⁻¹] ⊗ H^*(F)` under the algebra map that sends `λ` to the equivariant
parameter and is the usual inclusion on `H^*(F)`. -/
@[blueprint "is_localized_laurent_class"]
def IsLocalizedLaurentClass (F : Type) [TopologicalSpace F]
    (x : LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    LocalizedBorelLoopCohomology F ℂ → Prop :=
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  fun y => ∃ h : (LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[ℂ]
      LocalizedBorelLoopCohomology F ℂ,
    h (LaurentPolynomial.T 1 ⊗ₜ[ℂ] 1) = localizedLambda F ∧
      (∀ b, h (1 ⊗ₜ[ℂ] b) = embedOrdinaryToLocalized F b) ∧ h x = y

end HodgeAtoms
