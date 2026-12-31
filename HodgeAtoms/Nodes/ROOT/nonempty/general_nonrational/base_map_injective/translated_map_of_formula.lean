module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map

/-!
# A ring map given by the base formula is a translated coefficient map
-/

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- Multiplication of formal power series over a semiring is associative. -/
private theorem mvPowerSeries_mul_assoc {σ R : Type*} [Semiring R] (f g h : MvPowerSeries σ R) :
    f * g * h = f * (g * h) :=
  mul_assoc f g h

/-- A ring map on polynomial Novikov coefficients which is given, coefficient by coefficient, by
evaluating the bulk polynomials and the divisor exponentials at the translated parameters is a
translated coefficient map, with the identity on curve classes and no Laurent shift. -/
theorem isTranslatedEulerCoefficientMap_of_formula {MY U J σ : Type} [AddCommMonoid MY] [Fintype J]
    (energy : MY →+ ℝ) (hpos : ∀ β : MY, β ≠ 0 → 0 < energy β)
    (R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) MY energy))
    (hR : ∀ f ∈ R, ∀ β, f.coeff β ∈
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial U ℂ →+* MvPowerSeries U ℂ).range)
    (pairing : J → MY →+ ℂ)
    (bulk : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (constant : J → ℂ)
    (origin : ∀ j, (MvPowerSeries.constantCoeff (divisor j)).coeff 0 =
      algebraMap ℂ (LaurentSeries ℂ) (constant j))
    (ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hψ : let K := LaurentSeries ℂ
      let B := TauCeti.NovikovSeries K MY energy
      let coeffB := (algebraMap K B).comp (algebraMap ℂ K)
      let S := MvPowerSeries σ B
      ∀ (f : R) (p : MY → MvPolynomial U ℂ)
        (_hp : ∀ β, (p β : MvPowerSeries U ℂ) = f.1.coeff β) (β₀ : MY) (I : σ →₀ ℕ),
        let a₀ (β : MY) : ℂ := ∑ j : J, constant j * pairing j β
        let term (β : MY) : S :=
          MvPowerSeries.C (TauCeti.NovikovSeries.single β 1) *
            (MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk (p β) *
              (MvPowerSeries.C (coeffB (Complex.exp (a₀ β))) *
                NormedSpace.exp ((∑ j : J, divisor j * MvPowerSeries.C (coeffB (pairing j β))) -
                  MvPowerSeries.C (coeffB (a₀ β)))))
        {β : MY | (MvPowerSeries.coeff I (term β)).coeff β₀ ≠ 0}.Finite ∧
        (MvPowerSeries.coeff I (ψ f)).coeff β₀ =
          ∑ᶠ β : MY, (MvPowerSeries.coeff I (term β)).coeff β₀) :
    IsTranslatedEulerCoefficientMap energy energy R (AddMonoidHom.id MY) (0 : MY →+ ℤ) pairing
      bulk divisor constant ψ where
  polynomialCoefficients f δ := hR f.1 f.2 δ
  divisorAtOrigin := origin
  divisorExpSummable := translatedDivisorExpSummable energy hpos pairing divisor constant origin
  coefficients := by
    intro coeffB f p hp I β c d E term
    have hterm : term = fun δ => MvPowerSeries.C (TauCeti.NovikovSeries.single δ 1) *
        (MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk (p δ) * E δ) := by
      funext δ
      have h1 : HahnSeries.single ((0 : MY →+ ℤ) δ) (1 : ℂ) = 1 := HahnSeries.single_zero_one
      have h2 : term δ = MvPowerSeries.C (TauCeti.NovikovSeries.single (AddMonoidHom.id MY δ)
          (HahnSeries.single ((0 : MY →+ ℤ) δ) (1 : ℂ))) *
          MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk (p δ) * E δ := rfl
      rw [h2, h1, AddMonoidHom.id_apply]
      exact @mvPowerSeries_mul_assoc _ _ _ _ _ _
    rw [hterm]
    exact hψ f p hp β I

end HodgeAtoms
