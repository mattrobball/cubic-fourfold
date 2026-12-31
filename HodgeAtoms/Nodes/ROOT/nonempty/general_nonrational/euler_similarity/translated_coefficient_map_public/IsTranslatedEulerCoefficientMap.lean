module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing


public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

local notation "B" => TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
local notation "S" => MvPowerSeries σ B

/-- The divisor-equation formula characterizing a translated map on polynomial Novikov
coefficients. A class δ contributes its pushed-forward monomial with its prescribed Laurent
exponent, the bulk polynomial at the translated parameter, and the translated divisor
exponential. The constant term of this exponential is evaluated over ℂ. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map"]
structure IsTranslatedEulerCoefficientMap
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk : U → S) (divisor : J → S) (constant : J → ℂ)
    (ψ : R →+* S) : Prop where
  polynomialCoefficients : ∀ (f : R) (δ : M),
    f.1.coeff δ ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial U ℂ →+* MvPowerSeries U ℂ).range
  divisorAtOrigin : ∀ j, (MvPowerSeries.constantCoeff (divisor j)).coeff 0 =
    algebraMap ℂ (LaurentSeries ℂ) (constant j)
  divisorExpSummable :
    let coeffB := (algebraMap (LaurentSeries ℂ) B).comp (algebraMap ℂ (LaurentSeries ℂ))
    ∀ δ : M,
      let c : ℂ := ∑ j : J, constant j * pairing j δ
      let d : S := ∑ j : J, divisor j * (MvPowerSeries.C.comp coeffB) (pairing j δ)
      let remainder : S := d - (MvPowerSeries.C.comp coeffB) c
      Summable fun n : ℕ => NormedSpace.expSeries (LaurentSeries ℂ) S n (fun _ => remainder)
  coefficients :
    let coeffB := (algebraMap (LaurentSeries ℂ) B).comp (algebraMap ℂ (LaurentSeries ℂ))
    ∀ (f : R) (p : M → MvPolynomial U ℂ)
      (_hp : ∀ δ : M, (p δ : MvPowerSeries U ℂ) = f.1.coeff δ)
      (I : σ →₀ ℕ) (β : MY),
      let c (δ : M) : ℂ := ∑ j : J, constant j * pairing j δ
      let d (δ : M) : S := ∑ j : J, divisor j * MvPowerSeries.C (coeffB (pairing j δ))
      let E (δ : M) : S := MvPowerSeries.C (coeffB (Complex.exp (c δ))) *
        NormedSpace.exp (d δ - MvPowerSeries.C (coeffB (c δ)))
      let term (δ : M) : S :=
        MvPowerSeries.C (TauCeti.NovikovSeries.single (push δ)
          (HahnSeries.single (exponent δ) (1 : ℂ))) *
        MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk (p δ) * E δ
      Function.HasFiniteSupport
          (fun δ : M => (MvPowerSeries.coeff I (term δ)).coeff β) ∧
        (MvPowerSeries.coeff I (ψ f)).coeff β =
          ∑ᶠ δ : M, (MvPowerSeries.coeff I (term δ)).coeff β


end HodgeAtoms
