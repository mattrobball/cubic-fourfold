module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- At the joint constant term of a translated Euler coefficient map, only the zero curve
class contributes, and the remaining polynomial is evaluated at the constant terms of the
translated bulk coordinates. -/
theorem translatedMapOrigin
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    (ω : M →+ ℝ) (ωY : MY →+ ℝ)
    {R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)}
    (push : M →+ MY) (hpush : ∀ δ, push δ = 0 → δ = 0)
    (exponent : M →+ ℤ) (pairing : J → M →+ ℂ)
    (bulk : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (constant : J → ℂ)
    (ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
    (hψ : IsTranslatedEulerCoefficientMap ω ωY R push exponent pairing bulk divisor constant ψ)
    (f : R) (p : M → MvPolynomial U ℂ)
    (hp : ∀ δ, MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ)
    (ev : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) →+*
      LaurentSeries ℂ)
    (hev : ∀ g, ev g = (MvPowerSeries.coeff 0 g).coeff 0) :
    ev (ψ f) = MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ))
      (fun u => ev (bulk u)) (p 0) := by
  classical
  let B := TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY
  let S := MvPowerSeries σ B
  letI : CommRing B := TauCeti.NovikovSeries.instCommRing
  letI : Algebra (LaurentSeries ℂ) B := TauCeti.NovikovSeries.instAlgebra
  letI : CommRing S := MvPowerSeries.instCommRing
  let C : B →+* S := MvPowerSeries.C (σ := σ) (R := B)
  let coeffB :=
    (algebraMap (LaurentSeries ℂ) B).comp (algebraMap ℂ (LaurentSeries ℂ))
  let c : M → ℂ := fun δ => ∑ j : J, constant j * pairing j δ
  let d : M → S := fun δ =>
    ∑ j : J, divisor j * MvPowerSeries.C (σ := σ) (R := B) (coeffB (pairing j δ))
  let E : M → S := fun δ =>
    C (coeffB (Complex.exp (c δ))) *
      NormedSpace.exp (d δ - C (coeffB (c δ)))
  let term : M → S := fun δ =>
    C (TauCeti.NovikovSeries.single (push δ)
        (HahnSeries.single (exponent δ) (1 : ℂ))) *
      MvPolynomial.eval₂ ((MvPowerSeries.C (σ := σ) (R := B)).comp coeffB) bulk (p δ) *
      E δ
  have hcoeff := hψ.coefficients f p hp (0 : σ →₀ ℕ) (0 : MY)
  have hsum : (MvPowerSeries.coeff 0 (ψ f)).coeff 0 =
      ∑ᶠ δ : M, (MvPowerSeries.coeff 0 (term δ)).coeff 0 := by
    simpa only [term, E, d, c, coeffB, C] using hcoeff.2
  have hC (a : B) : ev (C a) = a.coeff 0 := by
    rw [hev, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_C]
  have hscalar : ev.comp (C.comp coeffB) = algebraMap ℂ (LaurentSeries ℂ) := by
    apply RingHom.ext
    intro a
    change ev (C (coeffB a)) = algebraMap ℂ (LaurentSeries ℂ) a
    rw [hC]
    change (coeffB a).coeff 0 = algebraMap ℂ (LaurentSeries ℂ) a
    have hcb : coeffB a = TauCeti.NovikovSeries.single 0
        (algebraMap ℂ (LaurentSeries ℂ) a) := rfl
    rw [hcb, TauCeti.NovikovSeries.coeff_single_same]
  have hE0 : E 0 = 1 := by
    have hc0 : c 0 = 0 := by simp [c]
    have hd0 : d 0 = 0 := by simp [d]
    simp [E, hc0, hd0, Complex.exp_zero, NormedSpace.exp_zero]
  have hterm (δ : M) (hne : δ ≠ 0) : ev (term δ) = 0 := by
    have hne' : push δ ≠ 0 := fun h => hne (hpush δ h)
    have hfirst : ev (C (TauCeti.NovikovSeries.single (push δ)
        (HahnSeries.single (exponent δ) (1 : ℂ)))) = 0 := by
      rw [hC, TauCeti.NovikovSeries.coeff_single_of_ne (Ne.symm hne')]
    simp only [term, map_mul, hfirst, zero_mul]
  have hterm0 : ev (term 0) =
      MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ))
        (fun u => ev (bulk u)) (p 0) := by
    have hfirst0 : (TauCeti.NovikovSeries.single (push 0)
        (HahnSeries.single (exponent 0) (1 : ℂ)) : B) = 1 := by
      simp [TauCeti.NovikovSeries.single_zero_one]
    have hC1 : ev (C (TauCeti.NovikovSeries.single (push 0)
        (HahnSeries.single (exponent 0) (1 : ℂ)))) = 1 := by
      rw [hfirst0]
      have hCone : C 1 = 1 := map_one C
      rw [hCone, map_one]
    have heval : ev (MvPolynomial.eval₂
        ((MvPowerSeries.C (σ := σ) (R := B)).comp coeffB) bulk (p 0)) =
        MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ))
          (fun u => ev (bulk u)) (p 0) := by
      change ev (MvPolynomial.eval₂Hom
        ((MvPowerSeries.C (σ := σ) (R := B)).comp coeffB) bulk (p 0)) = _
      rw [MvPolynomial.map_eval₂Hom, hscalar]
      rfl
    dsimp only [term]
    rw [hE0, mul_one, map_mul, hC1, one_mul, heval]
  have he : ev (ψ f) = ∑ᶠ δ : M, ev (term δ) := by
    rw [hev, hsum]
    simp only [hev]
  rw [he, finsum_eq_single _ 0 hterm, hterm0]

end HodgeAtoms
