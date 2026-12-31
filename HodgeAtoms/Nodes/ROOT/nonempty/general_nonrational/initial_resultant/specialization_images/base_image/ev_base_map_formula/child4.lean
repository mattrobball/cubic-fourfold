module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

variable {M U J V : Type} [AddCommMonoid M] [Fintype U] [Fintype J]
  {energy : M →+ ℝ}

local notation "K" => LaurentSeries ℂ
local notation "B" => TauCeti.NovikovSeries K M energy
local notation "S" => MvPowerSeries V B

/-- The full divisor character of the base substitution is one at the zero curve class.
The parameter constant term of the image of a single zero-class monomial is its polynomial
evaluated at the parameter constant terms of the bulk coordinates. Extracting the zero curve
coefficient gives evaluation at the extracted coordinates. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula.child4"]
theorem ev_base_map_formula_child4
    {curveDegree : M →+ ℤ} {variableWeight : U → ℤ}
    (rings : CoefficientRingsData M U ℂ energy curveDegree variableWeight)
    {bulk : U → S} {divisor : J → S} {constant : J → ℂ} {pairing : J → M →+ ℂ}
    {ψ : rings.polynomial →+* S}
    (hψ : IsTranslatedEulerCoefficientMap energy energy rings.polynomial
      (AddMonoidHom.id M) (0 : M →+ ℤ) pairing bulk divisor constant ψ)
    (q0 : B →+* K) (hq0 : ∀ a, q0 a = a.coeff 0)
    (p : MvPolynomial U ℂ) (f : rings.polynomial)
    (hf : f.1 = TauCeti.NovikovSeries.single 0 (p : MvPowerSeries U ℂ)) :
    let coeffB := (algebraMap K B).comp (algebraMap ℂ K)
    let c₀ : ℂ := ∑ j : J, constant j * pairing j 0
    let d₀ : S := ∑ j : J, divisor j * MvPowerSeries.C (coeffB (pairing j 0))
    let ev : S →+* K := q0.comp MvPowerSeries.constantCoeff
    (MvPowerSeries.C (coeffB (Complex.exp c₀)) *
      NormedSpace.exp (d₀ - MvPowerSeries.C (coeffB c₀)) : S) = 1 ∧
    MvPowerSeries.constantCoeff (ψ f) =
      MvPolynomial.eval₂ coeffB (fun u => MvPowerSeries.constantCoeff (bulk u)) p ∧
    ev (ψ f) = MvPolynomial.eval₂ (algebraMap ℂ K) (fun u => ev (bulk u)) p := by
  classical
  intro coeffB c₀ d₀ ev
  have hCharacter : (MvPowerSeries.C (coeffB (Complex.exp c₀)) *
      NormedSpace.exp (d₀ - MvPowerSeries.C (coeffB c₀)) : S) = 1 := by
    have hc : c₀ = 0 := by simp [c₀]
    have hd : d₀ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [(pairing j).map_zero, coeffB.map_zero, MvPowerSeries.C.map_zero]
      exact mul_zero _
    have hzero : (0 : S) - 0 = 0 := sub_zero (0 : S)
    rw [hc, hd, coeffB.map_zero, MvPowerSeries.C.map_zero, hzero,
      NormedSpace.exp_zero (𝔸 := S), Complex.exp_zero, coeffB.map_one,
      MvPowerSeries.C.map_one]
    exact mul_one (1 : S)
  refine ⟨hCharacter, ?_⟩
  let terms (δ : M) : MvPolynomial U ℂ := if δ = 0 then p else 0
  have hterms (δ : M) : (terms δ : MvPowerSeries U ℂ) = f.1.coeff δ := by
    rw [hf]
    by_cases hδ : δ = 0
    · subst δ
      simp [terms, TauCeti.NovikovSeries.coeff_single_same]
    · simp [terms, hδ]
  have himage : ψ f = MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk p := by
    apply MvPowerSeries.ext
    intro I
    apply TauCeti.NovikovSeries.ext
    intro β
    rw [(hψ.coefficients f terms hterms I β).2]
    rw [finsum_eq_single _ (0 : M)]
    · simp only [terms, ite_eq_left rfl, AddMonoidHom.id_apply, AddMonoidHom.zero_apply,
        HahnSeries.single_zero_one, TauCeti.NovikovSeries.single_zero_one, map_one]
      change (MvPowerSeries.coeff I
        (1 * MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk p *
          (MvPowerSeries.C (coeffB (Complex.exp c₀)) *
            NormedSpace.exp (d₀ - MvPowerSeries.C (coeffB c₀))))).coeff β = _
      rw [hCharacter]
      congr 2
      let value : S := MvPolynomial.eval₂ (MvPowerSeries.C.comp coeffB) bulk p
      exact (mul_one (1 * value)).trans (one_mul value)
    · intro δ hδ
      simp [terms, hδ]
  have hParameter : MvPowerSeries.constantCoeff (ψ f) =
      MvPolynomial.eval₂ coeffB (fun u => MvPowerSeries.constantCoeff (bulk u)) p := by
    rw [himage]
    simpa only [← RingHom.comp_assoc, MvPowerSeries.constantCoeff_comp_C, RingHom.id_comp]
      using MvPolynomial.hom_eval₂ (S₁ := S) (S₂ := B) p
        (MvPowerSeries.C.comp coeffB) MvPowerSeries.constantCoeff bulk
  refine ⟨hParameter, ?_⟩
  have hcoeff : q0.comp coeffB = algebraMap ℂ K := by
    apply RingHom.ext
    intro x
    simp [coeffB, hq0]
  change q0 (MvPowerSeries.constantCoeff (ψ f)) =
    MvPolynomial.eval₂ (algebraMap ℂ K) (fun u => ev (bulk u)) p
  rw [hParameter]
  simpa only [hcoeff, ev, RingHom.comp_apply] using
    MvPolynomial.hom_eval₂ p coeffB q0 (fun u => MvPowerSeries.constantCoeff (bulk u))

end HodgeAtoms
