module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

variable {M U J V : Type} [AddCommMonoid M] [Fintype U] [Fintype J] [Fintype V]
  {energy : M →+ ℝ}

local notation "K" => LaurentSeries ℂ
local notation "S" => MvPowerSeries V (TauCeti.NovikovSeries K M energy)

/-- For the base pullback characterized by the translated coefficient formula with identity
curve map and zero Laurent shift, taking the parameter constant term and then the zero curve
coefficient evaluates the source zero curve polynomial at the specialized bulk coordinates. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula"]
theorem evBaseMapFormula
    {curveDegree : M →+ ℤ} {variableWeight : U → ℤ}
    (rings : CoefficientRingsData M U ℂ energy curveDegree variableWeight)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    {bulk : U → S} {divisor : J → S} {constant : J → ℂ} {pairing : J → M →+ ℂ}
    {ψ : rings.polynomial →+* S}
    (hψ : IsTranslatedEulerCoefficientMap energy energy rings.polynomial
      (AddMonoidHom.id M) (0 : M →+ ℤ) pairing bulk divisor constant ψ)
    (ev : S →+* K) (hev : ∀ t, ev t = (MvPowerSeries.coeff 0 t).coeff 0) :
    (∀ (f : rings.polynomial) (p : M → MvPolynomial U ℂ),
      (∀ β, (p β : MvPowerSeries U ℂ) = f.1.coeff β) →
      ev (ψ f) = MvPolynomial.eval₂ (algebraMap ℂ K) (ev ∘ bulk) (p 0)) ∧
    ∃ coeff₀ : rings.polynomial →+* MvPolynomial U ℂ,
      (∀ f, (coeff₀ f : MvPowerSeries U ℂ) = f.1.coeff 0) ∧
      ev.comp ψ = (MvPolynomial.eval₂Hom (algebraMap ℂ K) (ev ∘ bulk)).comp coeff₀ := by
  classical
  let B := TauCeti.NovikovSeries K M energy
  obtain ⟨q₀, hq₀⟩ := ESeries.exponentZeroRingHom («K» := K) energy positive
  have hevComp : ev = q₀.comp (MvPowerSeries.constantCoeff (σ := V) (R := B)) := by
    apply RingHom.ext
    intro t
    rw [hev, RingHom.comp_apply, hq₀, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hvalue (f : rings.polynomial) (p : M → MvPolynomial U ℂ)
      (hp : ∀ β, (p β : MvPowerSeries U ℂ) = f.1.coeff β) :
      ev (ψ f) = MvPolynomial.eval₂ (algebraMap ℂ K) (ev ∘ bulk) (p 0) := by
    let monomial (β : M) : rings.polynomial :=
      ⟨TauCeti.NovikovSeries.single β (p β : MvPowerSeries U ℂ), by
        apply (rings.polynomial_mem_iff _).2
        intro γ
        by_cases h : γ = β
        · subst γ
          exact ⟨p β, (TauCeti.NovikovSeries.coeff_single_same β _).symm⟩
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne h]
          exact Subring.zero_mem _⟩
    let term (β : M) : K := (MvPowerSeries.constantCoeff (ψ (monomial β))).coeff 0
    have hsum : (MvPowerSeries.constantCoeff (ψ f)).coeff 0 = ∑ᶠ β : M, term β :=
      ((evBaseMapFormulaChild2 rings hψ f p hp).1 0).2
    have hnonzero (β : M) (hβ : β ≠ 0) : term β = 0 := by
      have hmon := evBaseMapFormula_child1 rings positive hψ β (p β)
      change MvPowerSeries.constantCoeff (ψ (monomial β)) = _ at hmon
      change (MvPowerSeries.constantCoeff (ψ (monomial β))).coeff 0 = 0
      -- The exponent-zero map kills the single Novikov factor at β.
      rw [← hq₀, hmon, map_mul, map_mul, hq₀,
        TauCeti.NovikovSeries.coeff_single_of_ne (Ne.symm hβ), zero_mul, zero_mul]
    rw [hev, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hsum,
      finsum_eq_single _ (0 : M) hnonzero]
    calc
      term 0 = (q₀.comp MvPowerSeries.constantCoeff) (ψ (monomial 0)) := (hq₀ _).symm
      _ = MvPolynomial.eval₂ (algebraMap ℂ K)
          ((q₀.comp MvPowerSeries.constantCoeff) ∘ bulk) (p 0) :=
        (ev_base_map_formula_child4 rings hψ q₀ hq₀ (p 0) (monomial 0) rfl).2.2
      _ = _ := by rw [← hevComp]
  obtain ⟨qSrc, hqSrc⟩ :=
    ESeries.exponentZeroRingHom («K» := MvPowerSeries U ℂ) energy positive
  let poly : MvPolynomial U ℂ →+* MvPowerSeries U ℂ := MvPolynomial.coeToMvPowerSeries.ringHom
  have hPoly (f : rings.polynomial) (β : M) : f.1.coeff β ∈ poly.range :=
    (rings.polynomial_mem_iff f.1).mp f.2 β
  let polynomialEquiv : MvPolynomial U ℂ ≃+* poly.range :=
    RingEquiv.ofBijective poly.rangeRestrict
      ⟨fun _ _ h => MvPolynomial.coe_injective U ℂ (congrArg Subtype.val h),
        poly.rangeRestrict_surjective⟩
  let qRange : rings.polynomial →+* poly.range :=
    (qSrc.comp rings.polynomial.subtype).codRestrict poly.range fun f => by
      change qSrc f.1 ∈ poly.range
      rw [hqSrc]
      exact hPoly f 0
  let coeff₀ : rings.polynomial →+* MvPolynomial U ℂ := polynomialEquiv.symm.toRingHom.comp qRange
  have hcoe (a : poly.range) : (polynomialEquiv.symm a : MvPowerSeries U ℂ) = a.1 :=
    congrArg Subtype.val (polynomialEquiv.apply_symm_apply a)
  have hcoeff₀ (f : rings.polynomial) : (coeff₀ f : MvPowerSeries U ℂ) = f.1.coeff 0 := by
    change (polynomialEquiv.symm (qRange f) : MvPowerSeries U ℂ) = f.1.coeff 0
    exact (hcoe (qRange f)).trans (hqSrc f.1)
  refine ⟨hvalue, coeff₀, hcoeff₀, ?_⟩
  apply RingHom.ext
  intro f
  let p (β : M) : MvPolynomial U ℂ := polynomialEquiv.symm ⟨f.1.coeff β, hPoly f β⟩
  have hp (β : M) : (p β : MvPowerSeries U ℂ) = f.1.coeff β :=
    hcoe ⟨f.1.coeff β, hPoly f β⟩
  have hzero : p 0 = coeff₀ f :=
    MvPolynomial.coe_injective U ℂ ((hp 0).trans (hcoeff₀ f).symm)
  change ev (ψ f) = MvPolynomial.eval₂ (algebraMap ℂ K) (ev ∘ bulk) (coeff₀ f)
  exact (hvalue f p hp).trans
    (congrArg (MvPolynomial.eval₂ (algebraMap ℂ K) (ev ∘ bulk)) hzero)

end HodgeAtoms
