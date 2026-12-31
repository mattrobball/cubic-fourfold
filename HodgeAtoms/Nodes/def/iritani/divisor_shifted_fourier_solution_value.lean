module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Analysis.Complex.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- Divisor-shifted evaluation of `M(τ)v` for a degree-two (hence nilpotent)
shift. This requires `τ 0 0 = shift` (`τ` at exponent `0` and the empty
bulk monomial equals `shift`): finite contribution support does not impose
it. Write `τ = shift + τ0` at the origin, where `τ0`
agrees with `τ` away from the origin and is `τ - shift` at the origin; under
the required equality `τ0` at the origin is `0`, i.e. `τ0` has zero constant
term. Without that equality the constant term of `τ0` would be
`τ 0 0 - shift`, which need not vanish.
Evaluate the zero-constant part `τ0` by ordinary substitution
(`OrdinaryFourierSolutionValue`), with Novikov character
`exp(pairing d)`, and multiply the result by `exp(shift / z)` on the left.
This is the divisor equation
`M(τ)v = exp(shift/z) M(τ - shift; Q * exp(pairing)) v`.
The constant `shift` is therefore not substituted repeatedly into `M`;
the ordinary evaluation is applied only to `τ0`, and the final
convolution with `exp(shift/z)` is required to have finite support
before it is summed. The coefficients are complex, as in Iritani's
Proposition 4.8 and in `OrdinaryFourierSolutionValue`. -/
@[blueprint "divisor_shifted_fourier_solution_value"]
def DivisorShiftedFourierSolutionValue (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (shift : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (pairing : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) : Prop :=
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  τ 0 0 = shift ∧ ∃ mid : L → (J →₀ ℕ) → ℤ → H,
    OrdinaryFourierSolutionValue Y bulkDegree exponent
      (fun d => Complex.exp (pairing d))
      (fun l m => if l = 0 ∧ m = 0 then τ l m - shift else τ l m) v mid ∧
    ∀ l m p,
      (Function.support fun k : ℕ =>
        ((k.factorial : ℂ)⁻¹ • shift ^ k) * mid l m (p + (k : ℤ))).Finite ∧
      out l m p = ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • shift ^ k) * mid l m (p + (k : ℤ))

end HodgeAtoms
