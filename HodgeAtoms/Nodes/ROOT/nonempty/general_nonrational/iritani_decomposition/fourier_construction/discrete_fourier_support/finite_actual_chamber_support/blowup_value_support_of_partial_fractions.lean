module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_ordinary_curve_coord_surjective
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.of_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_ordinary_discrete_mode.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_pole_support

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Blowup-side value existence and negative-shift support, conditional only on
the partial fraction closure `hPF`; the pole implication is discharged by
`blowupPoleSupport`. -/
theorem blowupValueSupportOfPartialFractions
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterTarget X I).left) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool) (v : HT) (vOdd : Bool),
      let coeff (d : D) (m : J →₀ ℕ) : ℤ → HT := fun i =>
        if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m 0
        else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m (-i).toNat
        else 0
    let FXt := ComplexPoint Bl[X.over,I]
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW : AddSubmonoid Λ := lat.2.1.1
    let CXt : AddSubmonoid Λ := lat.2.1.2.2
    let sGen : Λ := (0, ![0, 0, 1])
    let qGen : Λ := (0, ![0, 1, -1])
    let yGen : Λ := (0, ![0, 1, 0])
    let exponent (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • sGen
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorXt X.over I g c) →
      ∀ (exceptional : Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))),
        exceptional.val = LaurentPolynomial.C
          (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) :
            OrdinaryCohomologyRing FXt ℂ) →
        let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)
        let isMode (d : D) (m : J →₀ ℕ) (k : ℤ) (value : ModeValue) : Prop :=
          ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
            BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) ∧
            RegularFixedDivisorKirwanValue FXt exceptional
              ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ))
                units k).1.1 * localizedBorelTranslate FXt (fun _ _ => rfl) (-k)
                  ((masterBorelRestrictionHom X.over I g w).2.2)) value
        let contributes (d : D) (k : ℤ) : Prop :=
          ∃ (m : J →₀ ℕ) (value : ModeValue), isMode d m k value ∧ ∃ n, value.coeff n ≠ 0
        (∀ (d : D) (m : J →₀ ℕ) (w : LocalizedBorelLoopCohomology Wpt ℂ),
          BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) →
          FixedDivisorBorelPartialFractions FXt
            (fun k => masterNormalFactorXt X.over I g (k.val : ℤ))
            ((masterBorelRestrictionHom X.over I g w).2.2)) →
        (∀ d m k, Nonempty {value : ModeValue // isMode d m k value}) ∧
        (∀ (d : D) (k : ℤ), k < 0 → contributes d k →
          lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) - (-k).toNat • yGen ∈ QW ∧
          ∃ gam : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
            gam.val + (-k).toNat • yGen ∧
            exponent d k = gam.val + (-k).toNat • qGen) := by
  intro W D Wpt HT A B cor hB J _ bulk odd v vOdd coeff FXt Λ lat QW CXt sGen qGen yGen
    exponent units hunits exceptional hexceptional ModeValue isMode contributes hPF
  classical
  letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  -- exceptional is a central nilpotent
  let Dclass : OrdinaryCohomologyRing FXt ℂ :=
    DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
  have hnil : IsNilpotent exceptional := by
    obtain ⟨hDcenter, hDnil⟩ := masterExceptionalClass_central_nilpotent X.over I g
    obtain ⟨N, hN⟩ := hDnil.map
      (LaurentPolynomial.C : OrdinaryCohomologyRing FXt ℂ →+* LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))
    refine ⟨N, ?_⟩
    apply Subtype.ext
    have hval : (exceptional : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) = LaurentPolynomial.C Dclass := hexceptional
    have hpow : ((exceptional : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) ^ N) =
        (LaurentPolynomial.C Dclass) ^ N := by rw [hval]
    rw [show ((exceptional : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))) ^ N).val =
      (exceptional : LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) ^ N from rfl, hpow]
    exact hN
  -- the matching theorem for the blowup fixed divisor
  have hnormal : ∀ c : ℤ, masterNormalFactorXt X.over I g c =
      (some ⟨exceptional, hnil⟩).elim
        (-(localizedLambda FXt) + (c : ℂ) • localizedZ FXt)
        (fun d : {d : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)) //
            IsNilpotent d} =>
          localizedLambda FXt - fixedDivisorBorelLaurentEvaluation FXt d.val.val +
          (c : ℂ) • localizedZ FXt) := by
    intro c
    simp only [Option.elim_some]
    rw [(embedOrdinaryToLocalized_spec).2.2 X.over I g c]
    rw [hexceptional]
    rw [(fixedDivisorBorelLaurentEvaluation_spec FXt).1]
    abel
  have hmatch : ∀ (w : LocalizedBorelLoopCohomology Wpt ℂ),
      FixedDivisorBorelPartialFractions FXt
        (fun k => masterNormalFactorXt X.over I g (k.val : ℤ))
        ((masterBorelRestrictionHom X.over I g w).2.2) →
      FixedDivisorShiftedKirwanMatching FXt (some ⟨exceptional, hnil⟩)
        (masterNormalFactorXt X.over I g) ((masterBorelRestrictionHom X.over I g w).2.2) := by
    intro w hPFw
    refine fixedDivisorShiftedKirwanMatching_of_partialFractions FXt
      (some ⟨exceptional, hnil⟩) (masterNormalFactorXt X.over I g) units hunits hnormal
      ((masterBorelRestrictionHom X.over I g w).2.2) ?_
    simpa using hPFw
  -- clause 1: a value exists for every d, m, k
  have hvalue : ∀ (d : D) (m : J →₀ ℕ) (k : ℤ),
      Nonempty {value : ModeValue // isMode d m k value} := by
    intro d m k
    obtain ⟨w, hw, _hX, _hZ, _hXt, hXtpole, _hXpole⟩ :=
      masterRationalityPoleSupport X I r hr codimension g B cor hB bulk odd v vOdd d m
    have hPFw : FixedDivisorBorelPartialFractions FXt
        (fun j => masterNormalFactorXt X.over I g (j.val : ℤ))
        ((masterBorelRestrictionHom X.over I g w).2.2) := hPF d m w hw
    have hm := hmatch w hPFw
    rw [fixedDivisorShiftedKirwanMatching_iff] at hm
    obtain ⟨_hPF', _factor, _hfac, hforall⟩ := hm
    obtain ⟨p, a, hpres⟩ := fixedDivisorBorelPartialFractions_exists FXt _ _ hPFw
    rw [fixedDivisorBorelPartialFractionPresentation_def FXt] at hpres
    have hden : ∀ j ∈ a.support, IsUnit ((fun k : ℕ+ =>
        if ((some ⟨exceptional, hnil⟩).map Subtype.val).isNone then
          -masterNormalFactorXt X.over I g k.val
        else masterNormalFactorXt X.over I g k.val) j) := by
      intro j hj
      have hunit := hpres.1 j hj
      simpa using hunit
    have hagree := (hforall p a hden (by simpa using hpres.2)).2
    let value : ModeValue :=
      fixedDivisorOrdinaryDiscreteMode FXt
        ((some ⟨exceptional, hnil⟩).map Subtype.val) p a k
    have hfactor_eq : _factor = units := by
      funext c
      apply Units.ext
      apply Subtype.ext
      exact (_hfac c).trans (hunits c).symm
    have hreg : RegularFixedDivisorKirwanValue FXt exceptional
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ))
          units k).1.1 * localizedBorelTranslate FXt (fun _ _ => rfl) (-k)
            ((masterBorelRestrictionHom X.over I g w).2.2)) value := by
      have h0 := (hagree k value).mpr rfl
      simpa [hfactor_eq] using h0
    refine ⟨⟨value, ?_⟩⟩
    refine ⟨w, hw, ?_⟩
    simpa using hreg
  -- negative-shift support from nontrivial value and pole support
  have hneg : ∀ (d : D) (k : ℤ), k < 0 → contributes d k →
      lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) - (-k).toNat • yGen ∈ QW ∧
      ∃ gam : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
        gam.val + (-k).toNat • yGen ∧
        exponent d k = gam.val + (-k).toNat • qGen := by
    intro d k hk hcontrib
    obtain ⟨m, value, hmode, n, hn⟩ := hcontrib
    obtain ⟨w', hw', hregw'⟩ := hmode
    have hvalue_ne : value ≠ 0 := by
      intro hzero
      apply hn
      simp [hzero]
    -- the chosen rational-loop coefficient w from masterRationalityPoleSupport
    obtain ⟨w, hw, _hX, _hZ, _hXt, hXtpole, _hXpole⟩ :=
      masterRationalityPoleSupport X I r hr codimension g B cor hB bulk odd v vOdd d m
    have hweq : w' = w := borelLoopExpansionAtInfinity_eq_of_same (Y := Wpt) (R := ℂ) hw' hw
    have hPFw : FixedDivisorBorelPartialFractions FXt
        (fun j => masterNormalFactorXt X.over I g (j.val : ℤ))
        ((masterBorelRestrictionHom X.over I g w).2.2) := hPF d m w hw
    have hpole' : HasPoleAlongHomogeneousParameter FXt
        ((MvPolynomial.X true : MvPolynomial Bool ℂ) + (((-k).toNat : ℕ) : ℂ) • (MvPolynomial.X false : MvPolynomial Bool ℂ))
        ((masterBorelRestrictionHom X.over I g w').2.2) :=
      blowupPoleSupport X I r hr codimension g units hunits exceptional hexceptional
        ((masterBorelRestrictionHom X.over I g w').2.2) k hk value hregw' hvalue_ne
    have hrestrict_eq : (masterBorelRestrictionHom X.over I g w').2.2 =
        (masterBorelRestrictionHom X.over I g w).2.2 := by rw [hweq]
    rw [hrestrict_eq] at hpole'
    have hjpos : 0 < (-k).toNat := by omega
    -- apply pole support at j = (-k).toNat
    have hcoord := hXtpole (-k).toNat hjpos hpole'
    obtain ⟨e, he⟩ := hcoord
    let gam : QW := e
    have hcoord_eq : lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
        gam.val + (-k).toNat • yGen := by
      have h := he
      -- he : lat.1.2.1 ... = (0, ![0, j, 0]) + e.val
      have hy : ((0, ![0, ((-k).toNat : ℤ), 0]) : Λ) =
          ((-k).toNat : ℕ) • yGen := by
        apply Prod.ext
        · change (0 : N₁[X.over]) = (-k).toNat • (0 : N₁[X.over])
          simp
        · change (![0, ((-k).toNat : ℤ), 0] : Fin 3 → ℤ) =
              (-k).toNat • (![0, 1, 0] : Fin 3 → ℤ)
          funext i
          fin_cases i <;> simp [nsmul_eq_mul]
      rw [h, hy, add_comm]
    refine ⟨?_, ⟨gam, hcoord_eq, ?_⟩⟩
    · have heq : lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) - (-k).toNat • yGen =
          gam.val := by
        rw [hcoord_eq]
        abel
      rw [heq]
      exact gam.property
    · show lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • sGen =
        gam.val + (-k).toNat • qGen
      rw [hcoord_eq]
      let j : ℕ := (-k).toNat
      change gam.val + j • yGen + k • sGen = gam.val + j • qGen
      have htoNat : (j : ℤ) = -k := by
        change (((-k).toNat : ℕ) : ℤ) = -k
        exact Int.toNat_of_nonneg (by omega)
      have hk' : k = -(j : ℤ) := by omega
      have hks : k • sGen = -(j • sGen) := by
        have h1 : (j : ℤ) • sGen = j • sGen := by simp
        calc k • sGen = (-(j : ℤ)) • sGen := by rw [hk']
          _ = -((j : ℤ) • sGen) := by rw [neg_smul]
          _ = -(j • sGen) := by rw [h1]
      have hq : qGen = yGen - sGen := by
        apply Prod.ext
        · change (0 : N₁[X.over]) = (0 : N₁[X.over]) - 0
          simp
        · change (![0, 1, -1] : Fin 3 → ℤ) = ![0, 1, 0] - ![0, 0, 1]
          funext i
          fin_cases i <;> simp
      have hysub : j • (yGen - sGen) = j • yGen - j • sGen := by
        induction j with
        | zero => simp
        | succ j ih =>
            rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
            abel
      calc gam.val + j • yGen + k • sGen = gam.val + j • yGen - j • sGen := by
            rw [hks]; abel
        _ = gam.val + (j • yGen - j • sGen) := by abel
        _ = gam.val + j • (yGen - sGen) := by rw [hysub]
        _ = gam.val + j • qGen := by rw [hq]
  refine ⟨hvalue, ?_⟩
  intro d k hk hcontrib
  have h := hneg d k hk hcontrib
  refine ⟨h.1, h.2⟩

end HodgeAtoms
