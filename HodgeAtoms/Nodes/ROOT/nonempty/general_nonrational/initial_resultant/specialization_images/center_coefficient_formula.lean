module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_coefficient_formula
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries

public section

open scoped MvPowerSeries.WithPiTopology BigOperators

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J] [Fintype σ]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

local notation "BS" => TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
local notation "SS" => MvPowerSeries σ BS

/-- The finite-support coefficient expansion of a translated Euler coefficient map, with
replacements for the bulk and divisor maps and an explicit exponent function. -/
theorem centerCoefficientFormula
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω))
    (push : M →+ MY) (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk bulk' : U → SS) (divisor divisor' : J → SS)
    (constant : J → ℂ) (ψ : R →+* SS)
    (h : IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing bulk divisor constant ψ)
    (hbulk : bulk = bulk') (hdivisor : divisor = divisor')
    (eFun : M → ℤ) (heFun : ∀ δ : M, exponent δ = eFun δ)
    (f : R) (p : M → MvPolynomial U ℂ)
    (hp : ∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ)
    (I : σ →₀ ℕ) (β : MY) :
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY ωY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σ B
    let a (δ : M) : S := ∑ j : J, divisor' j *
      MvPowerSeries.C (σ := σ) (R := B) (algebraMap ℂ B (pairing j δ))
    let a₀ (δ : M) : ℂ := ∑ j : J, constant j * pairing j δ
    let χ (δ : M) : S :=
      MvPowerSeries.C (σ := σ) (R := B) (algebraMap ℂ B (Complex.exp (a₀ δ))) *
        NormedSpace.exp (a δ -
          MvPowerSeries.C (σ := σ) (R := B) (algebraMap ℂ B (a₀ δ)))
    let term (δ : M) : S :=
      MvPowerSeries.C (σ := σ) (R := B) (TauCeti.NovikovSeries.single (push δ)
        (HahnSeries.single (eFun δ) (1 : ℂ))) *
        MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σ) (R := B)).comp (algebraMap ℂ B))
          bulk' (p δ) * χ δ
    {δ : M | (MvPowerSeries.coeff I (term δ)).coeff β ≠ 0}.Finite ∧
      (MvPowerSeries.coeff I (ψ f)).coeff β =
        ∑ᶠ δ : M, (MvPowerSeries.coeff I (term δ)).coeff β := by
  exact translatedCoefficientFormula ω ωY R push exponent pairing bulk bulk' divisor divisor'
    constant ψ h hbulk hdivisor eFun heFun f p hp I β

end HodgeAtoms
