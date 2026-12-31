module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

namespace HodgeAtoms

variable {M U J V : Type} [AddCommMonoid M] [Fintype U] [Fintype J]
  {energy : M →+ ℝ}

local notation "B" => TauCeti.NovikovSeries (LaurentSeries ℂ) M energy
local notation "S" => MvPowerSeries V B

/-- The joint parameter constant term of the base pullback sums the constant terms
of the images of the source monomials. Each output coefficient has only finitely
many contributing source classes, and the resulting series is finite below each
energy bound. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula.child2"]
theorem evBaseMapFormulaChild2
    {curveDegree : M →+ ℤ} {variableWeight : U → ℤ}
    (rings : CoefficientRingsData M U ℂ energy curveDegree variableWeight)
    {bulk : U → S} {divisor : J → S} {constant : J → ℂ} {pairing : J → M →+ ℂ}
    {ψ : rings.polynomial →+* S}
    (hψ : IsTranslatedEulerCoefficientMap energy energy rings.polynomial
      (AddMonoidHom.id M) (0 : M →+ ℤ) pairing bulk divisor constant ψ)
    (f : rings.polynomial) (p : M → MvPolynomial U ℂ)
    (hp : ∀ δ, (p δ : MvPowerSeries U ℂ) = f.1.coeff δ) :
    let monomial (δ : M) : rings.polynomial :=
      ⟨TauCeti.NovikovSeries.single δ (p δ : MvPowerSeries U ℂ), by
        apply (rings.polynomial_mem_iff _).2
        intro γ
        by_cases h : γ = δ
        · subst γ
          exact ⟨p δ, (TauCeti.NovikovSeries.coeff_single_same δ _).symm⟩
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne h]
          exact Subring.zero_mem _⟩
    let summand (δ : M) : B := MvPowerSeries.constantCoeff (ψ (monomial δ))
    let result : B := MvPowerSeries.constantCoeff (ψ f)
    (∀ β : M, {δ : M | (summand δ).coeff β ≠ 0}.Finite ∧
      result.coeff β = ∑ᶠ δ : M, (summand δ).coeff β) ∧
    ∀ E : ℝ, {β : M | energy β ≤ E ∧ result.coeff β ≠ 0}.Finite := by
  intro monomial summand result
  classical
  let q (δ : M) : M → MvPolynomial U ℂ := Pi.single δ (p δ)
  have hpSingle (δ γ : M) :
      (q δ γ : MvPowerSeries U ℂ) = (monomial δ).1.coeff γ := by
    change (q δ γ : MvPowerSeries U ℂ) =
      (TauCeti.NovikovSeries.single δ (p δ : MvPowerSeries U ℂ)).coeff γ
    by_cases h : γ = δ
    · subst γ
      rw [TauCeti.NovikovSeries.coeff_single_same, show q δ δ = p δ from Pi.single_eq_same _ _]
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne h, show q δ γ = 0 from Pi.single_eq_of_ne h _]
      exact MvPolynomial.coe_zero
  have hterm (δ β : M) :=
    (hψ.coefficients (monomial δ) (q δ) (hpSingle δ) 0 β).2.trans
      (finsum_eq_single _ δ (by
        intro γ hγ
        simp [q, Pi.single_eq_of_ne hγ]))
  simp only [q, Pi.single_eq_same, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hterm
  have hcoeff (β : M) : {δ : M | (summand δ).coeff β ≠ 0}.Finite ∧
      result.coeff β = ∑ᶠ δ : M, (summand δ).coeff β := by
    simpa only [← hterm, result, summand, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      Function.HasFiniteSupport, Function.support]
      using hψ.coefficients f p hp 0 β
  have hsupport (E : ℝ) : {β : M | energy β ≤ E ∧ result.coeff β ≠ 0}.Finite := by
    simpa only [and_comm] using result.finite_le E
  exact ⟨hcoeff, hsupport⟩

end HodgeAtoms
