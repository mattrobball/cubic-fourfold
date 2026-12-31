module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic

public section

open scoped MvPowerSeries.WithPiTopology BigOperators

namespace HodgeAtoms

variable {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
  (ω : M →+ ℝ) (ωY : MY →+ ℝ)

/-- The coefficient formula of a translated Euler coefficient map, with the coefficient-field
algebra structure written as `algebraMap ℂ B` and the pushed equation written with an explicit
exponent function. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_coefficient_formula"]
theorem translatedCoefficientFormula :
    let K := LaurentSeries ℂ
    letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
    letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
    letI : CharZero K :=
      charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
    let B := TauCeti.NovikovSeries K MY ωY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
    let S := MvPowerSeries σ B
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)) →
    (push : M →+ MY) → (exponent : M →+ ℤ) → (pairing : J → M →+ ℂ) →
    (bulk bulk' : U → S) → (divisor divisor' : J → S) →
    (constant : J → ℂ) → (ψ : R →+* S) →
    IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing bulk divisor constant ψ →
    bulk = bulk' → divisor = divisor' →
    (eFun : M → ℤ) → (∀ δ : M, exponent δ = eFun δ) →
    (f : R) → (p : M → MvPolynomial U ℂ) →
    (∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ) →
    (I : σ →₀ ℕ) → (β : MY) →
    let a (δ : M) : S := ∑ j : J, divisor' j *
      MvPowerSeries.C (σ := σ) (R := B) (algebraMap ℂ B (pairing j δ))
    let c (δ : M) : ℂ := ∑ j : J, constant j * pairing j δ
    let χ (δ : M) : S :=
      MvPowerSeries.C (σ := σ) (R := B) (algebraMap ℂ B (Complex.exp (c δ))) *
        NormedSpace.exp (a δ - MvPowerSeries.C (σ := σ) (R := B) (algebraMap ℂ B (c δ)))
    let term (δ : M) : S :=
      MvPowerSeries.C (σ := σ) (R := B) (TauCeti.NovikovSeries.single (push δ)
        (HahnSeries.single (eFun δ) (1 : ℂ))) *
        MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σ) (R := B)).comp (algebraMap ℂ B))
          bulk' (p δ) * χ δ
    {δ : M | (MvPowerSeries.coeff I (term δ)).coeff β ≠ 0}.Finite ∧
      (MvPowerSeries.coeff I (ψ f)).coeff β =
        ∑ᶠ δ : M, (MvPowerSeries.coeff I (term δ)).coeff β := by
  intro K B S R push exponent pairing bulk bulk' divisor divisor' constant ψ
  intro h hbulk hdivisor eFun heFun f p hp I β
  letI : Field K := inferInstanceAs (Field (LaurentSeries ℂ))
  letI : Algebra ℂ K := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))
  letI : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  letI : CommRing B := TauCeti.NovikovSeries.instCommRing
  letI : Algebra ℂ B := TauCeti.NovikovSeries.instAlgebra
  have hcompB :
      (algebraMap (LaurentSeries ℂ)
        (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)).comp
          (algebraMap ℂ (LaurentSeries ℂ)) = algebraMap ℂ B := by
    ext x
    rw [RingHom.comp_apply, TauCeti.NovikovSeries.algebraMap_apply,
      TauCeti.NovikovSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hp' : ∀ δ : M, (p δ : MvPowerSeries U ℂ) = f.1.coeff δ := by
    intro δ
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    exact hp δ
  obtain ⟨hfin, hcoef⟩ := h.coefficients f p hp' I β
  constructor
  · simp only [hbulk, hdivisor, heFun, hcompB] at hfin
    simpa only [Function.HasFiniteSupport, Function.support] using hfin
  · simp only [hbulk, hdivisor, heFun, hcompB] at hcoef
    rw [hcoef]

end HodgeAtoms
