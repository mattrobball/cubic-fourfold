module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.loop_operator_public.qrrOperator
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)

/-- The Chern character classes of the weight parts of `V`. -/
def weightChernCharacter {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) (α : W) (l : ℕ) :
    CohomologyRing F :=
  bundleChernCharacter F (V α) l

/-- The exponent of `c(V)`, a polynomial in `λ⁻¹` with coefficients in the cohomology of `F`:
`Σ_{0 ≤ k ≤ dim F} (Σ_{α ≠ 0} a_{α,k} ch_k(V_α)) λ⁻ᵏ`, where `a_{α,k} = twistParameter α k` is the
scalar coefficient (`0` for `k = 0`, `(-1)^k (k-1)! α⁻ᵏ` for `k ≥ 1` and `α ≠ 0`). The scalar
`a_{α,k}` does not contain `λ`; the parent's full parameter is `s^(α)_k = a_{α,k} λ⁻ᵏ`, so no
further factor of `λ⁻ᵏ` is applied. The weight `α = 0`, if present, contributes `0` (the inverse
`α⁻ᵏ` is not evaluated there), so the sum is effectively over the nonzero weights. The classes
`ch_k(V_α)` with `k > dim F` vanish, so the sum stops at `dim F`. -/
def twistExponent {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) :
    Polynomial (CohomologyRing F) :=
  ∑ k ∈ Finset.range (TopologicalSpace.dim F.over.left + 1), Polynomial.monomial k
    (∑ α : W, if (α : ℤ) = 0 then 0 else
      twistParameter (α : ℤ) k • weightChernCharacter F V α k)

/-- The class `c(V)^ε`, the exponential of `ε` times the nilpotent exponent `twistExponent F V`,
as a polynomial in `λ⁻¹` with coefficients in the cohomology of `F`. The weights in `W` are
nonzero (`hW`), so the scalar coefficients `twistParameter α k` are the full parameters
`s_k^(α) = twistParameter α k • λ⁻ᵏ` with the `λ⁻ᵏ` factor supplied by the polynomial monomial. -/
def twistCohomologyClass {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (ε : ℤ) :
    Polynomial (CohomologyRing F) :=
  letI : Module ℚ (Polynomial (CohomologyRing F)) := Module.compHom _ (algebraMap ℚ ℂ)
  IsNilpotent.exp (ε • twistExponent F V)





/-- The twisted pairing `(a, b)^tw = ∫_F a ∪ b ∪ c(V)`, a polynomial in `λ⁻¹`. -/
def twistedPairing {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (a b : CohomologyRing F) : Polynomial ℂ :=
  (twistCohomologyClass F hW V 1).sum fun j c => Polynomial.monomial j
    (tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (a * b) c)

/-- The coefficient ring `A_F`. -/
abbrev variableRing (𝒜 : InvertibleSheaf F.over.left) {J : Type} [LinearOrder J] (pos : J → ℕ)
    (degx : J → ℤ) : AlgCat ℂ :=
  coefficientRing (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos

/-- The loop module `H_F`. -/
abbrev variableLoop (𝒜 : InvertibleSheaf F.over.left) {J : Type} [LinearOrder J] (pos : J → ℕ)
    (degx : J → ℤ) : Type :=
  loop (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (cohomologyPart F)

/-- The QRR operator `Δ_V` on the loop module `H_F`. The weights in `W` are nonzero (`hW`):
the normalized inverse Euler parameters are `s_k^(α) = (-1)^k (k-1)! (αλ)⁻ᵏ` for `k ≥ 1`
(and `0` for `k = 0`), which involve `α⁻ᵏ` and are undefined at `α = 0`. -/
def variableQrrOperator (𝒜 : InvertibleSheaf F.over.left) {J : Type} [LinearOrder J] (pos : J → ℕ)
    (degx : J → ℤ) {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    Module.End (variableRing F 𝒜 pos degx) (variableLoop F 𝒜 pos degx) :=
  qrrOperator F (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (fun α : W => (α : ℤ))
    (weightChernCharacter F V) (fun α hα => hW (hα ▸ α.2)) (fun α l => bundleChernCharacter_mem F (V α) l)

/-- The family of the twisted J-function at an input `t` over all the stages, for correlators `corr`
and a homogeneous basis `φ` of the cohomology with degrees `deg`. -/
def jFamily (𝒜 : InvertibleSheaf F.over.left) {J : Type} [LinearOrder J] (pos : J → ℕ)
    (degx : J → ℤ) {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (corr : ∀ m : ℕ, effectiveNumericalCurveClasses F.over.hom → (Fin m → CohomologyRing F) →
      (Fin m → ℕ) → Polynomial ℂ)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (t : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n) (n : ℕ) :
    LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos (CohomologyRing F) n :=
  jStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos corr φ deg (dualVectors F φ)
    (twistCohomologyClass F hW V (-1)).natDegree
    (fun j => (twistCohomologyClass F hW V (-1)).coeff j) n (t n)

end HodgeAtoms.QRR
