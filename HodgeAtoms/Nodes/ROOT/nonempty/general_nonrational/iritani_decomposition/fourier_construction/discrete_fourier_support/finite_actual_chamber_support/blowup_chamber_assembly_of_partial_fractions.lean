module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_ordinary_curve_coord_surjective
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_value_support_of_partial_fractions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_lattice_energy_finiteness
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop HodgeAtoms.Stack
open Filter Topology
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

/-- The five clauses of `blowupChamberSupport` (existence of regular mode values,
membership of the exponent in the actual `X̃` chamber, the negative-shift
decomposition, and the two chamber-energy packages), assembled from the single
hypothesis that each localized coefficient of the fundamental solution has finite
partial fractions with denominators `masterNormalFactorXt`. The mode-value and
negative-shift clauses come from `blowupValueSupportOfPartialFractions`; the
chamber-energy packages come from `blowupLatticeEnergyFiniteness`, with the
chamber-finiteness of the dual-cone interior supplied from an extension of the
master effective energy. -/
theorem blowupChamberAssemblyOfPartialFractions (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let EW : QW →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
      (masterBlowup_left X.over I ▸ ω)
    let exponent (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • sGen
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorXt X.over I g c) →
      ∀ (exceptional : Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))),
        exceptional.val = LaurentPolynomial.C
          (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) :
            OrdinaryCohomologyRing FXt ℂ) →
        (∀ (d : D) (m : J →₀ ℕ) (w : LocalizedBorelLoopCohomology Wpt ℂ),
          BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) →
          FixedDivisorBorelPartialFractions FXt
            (fun k => masterNormalFactorXt X.over I g (k.val : ℤ))
            ((masterBorelRestrictionHom X.over I g w).2.2)) →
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
        (∀ d m k, Nonempty {value : ModeValue // isMode d m k value}) ∧
        (∀ d k, contributes d k → exponent d k ∈ CXt) ∧
        (∀ (d : D) (k : ℤ), k < 0 → contributes d k →
          lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) - (-k).toNat • yGen ∈ QW ∧
          ∃ gam : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = gam.val + (-k).toNat • yGen ∧
            exponent d k = gam.val + (-k).toNat • qGen) ∧
        (∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CXt, l ≠ 0 → 0 < ℓ l) →
          ℓ ∈ @interior _
            (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
            {e | ∀ c : CXt, 0 ≤ e c.val} → ∀ E : ℝ,
          {q : D × ℤ | ℓ (exponent q.1 q.2) ≤ E ∧ contributes q.1 q.2}.Finite) ∧
        (∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CXt, l ≠ 0 → 0 < ℓ l) →
          (∀ q : QW, ℓ q.val = EW q) →
          ℓ ∈ @interior _
            (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
            {e | ∀ c : CXt, 0 ≤ e c.val} →
          0 < ℓ sGen ∧ 0 < ℓ qGen ∧ (∀ q : QW, q ≠ 0 → 0 < EW q) ∧
          (∀ (q : QW) (n : ℕ), ℓ (q.val + n • sGen) = EW q + (n : ℝ) * ℓ sGen) ∧
          (∀ (q : QW) (n : ℕ), ℓ (q.val + n • qGen) = EW q + (n : ℝ) * ℓ qGen) ∧
          ∀ E : ℝ, ∃ B : ℝ, ∀ (d : D) (k : ℤ), contributes d k →
            ℓ (exponent d k) ≤ E → (|k| : ℝ) ≤ B ∧
            (∀ gam : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = gam.val + (-k).toNat • yGen → EW gam ≤ B) ∧
            ∀ q : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = q.val → EW q ≤ B) := by
  intro W D Wpt HT A B cor hB J _ bulk odd v vOdd coeff FXt Λ lat QW CXt sGen qGen yGen EW
    exponent units hunits exceptional hexceptional hPF ModeValue isMode contributes
  classical
  let _ : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  have hv := blowupValueSupportOfPartialFractions X I r hr codimension g ω B cor hB
    bulk odd v vOdd units hunits exceptional hexceptional hPF
  let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  have hcone : CXt = QW ⊔ AddSubmonoid.closure {qGen} ⊔ AddSubmonoid.closure {sGen} :=
    (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).2
  have hQC : QW ≤ CXt := by
    rw [hcone]
    exact le_sup_left.trans le_sup_left
  have hsC : sGen ∈ CXt := by
    rw [hcone]
    exact AddSubmonoid.mem_sup_right (AddSubmonoid.mem_closure_of_mem (Set.mem_singleton sGen))
  have hqC : qGen ∈ CXt := by
    rw [hcone]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right
      (AddSubmonoid.mem_closure_of_mem (Set.mem_singleton qGen)))
  have hsne : sGen ≠ 0 := by
    intro h
    have hh := congrFun (congrArg Prod.snd h) 2
    simp [sGen] at hh
  have hqne : qGen ≠ 0 := by
    intro h
    have hh := congrFun (congrArg Prod.snd h) 1
    simp [qGen] at hh
  have hysum : yGen = qGen + sGen := by
    apply Prod.ext
    · change (0 : N₁[X.over]) = 0 + 0
      simp
    · change (![0, 1, 0] : Fin 3 → ℤ) = ![0, 1, -1] + ![0, 0, 1]
      funext i
      fin_cases i <;> simp
  have hcoord_QW : ∀ d : D, coord d ∈ QW := by
    intro d
    have hcoord_eq := (equivariantCurveLattice_coordinates (K := ℂ) (R := ℂ)
      (X := X.over) (I := I) (r := r) (hr := hr) (hcodim := codimension)
      (model := ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (g := g)).2
    have hmem := masterBlowupCurveEquiv_mem_effective X.over I d.property
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) ∈ lat.2.1.1
    rw [hcoord_eq]
    exact AddSubmonoid.mem_map.mpr ⟨masterBlowupCurveEquiv X.over I d.val, hmem, rfl⟩
  have hcoord_inj : Function.Injective coord := by
    intro d1 d2 h
    apply Subtype.ext
    apply (masterBlowupCurveEquiv X.over I).injective
    apply HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
      codimension _ g
    exact h
  have hneg : ∀ (d : D) (k : ℤ), k < 0 → contributes d k →
      ∃ gam : QW, coord d = gam.val + (-k).toNat • yGen ∧
        coord d + k • sGen = gam.val + (-k).toNat • qGen :=
    fun d k hk hc => (hv.2 d k hk hc).2
  refine ⟨hv.1, ?_, hv.2, ?_, ?_⟩
  · intro d k hc
    rcases lt_or_ge k 0 with hk | hk
    · obtain ⟨gam, _, he⟩ := hneg d k hk hc
      change coord d + k • sGen ∈ CXt
      rw [he]
      exact CXt.add_mem (hQC gam.property) (CXt.nsmul_mem hqC _)
    · have hk' : k • sGen = k.toNat • sGen := by
        calc
          _ = (k.toNat : ℤ) • sGen := by rw [Int.toNat_of_nonneg hk]
          _ = _ := natCast_zsmul sGen k.toNat
      change coord d + k • sGen ∈ CXt
      rw [hk']
      exact CXt.add_mem (hQC (hcoord_QW d)) (CXt.nsmul_mem hsC k.toNat)
  · intro ℓ hpos hint
    let _ : TopologicalSpace (Λ →+ ℝ) :=
      TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance
    obtain ⟨Ehom, _, _, hfin, _⟩ := masterEffectiveEnergy_exists_extension X.over I r hr
      codimension _ g (masterBlowup_left X.over I ▸ ω)
    -- A short segment from ℓ in the direction -Ehom stays in the dual cone.
    have hcont : Continuous (fun t : ℝ => ℓ - (AddMonoidHom.mulLeft t).comp Ehom) :=
      continuous_induced_rng.2 (continuous_pi fun a =>
        (continuous_const.sub (continuous_id.mul continuous_const) :
          Continuous fun t : ℝ => ℓ a - t * Ehom a))
    have h0 : ℓ - (AddMonoidHom.mulLeft (0 : ℝ)).comp Ehom = ℓ := by
      ext a
      change ℓ a - 0 * Ehom a = ℓ a
      simp
    have hev : ∀ᶠ t in nhds (0 : ℝ), ℓ - (AddMonoidHom.mulLeft t).comp Ehom ∈
        interior {e : Λ →+ ℝ | ∀ c : CXt, 0 ≤ e c.val} :=
      hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by rw [h0]; exact hint))
    obtain ⟨t, ht, htpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
    have hfinQW : ∀ E : ℝ, {q : QW | ℓ q.val ≤ E}.Finite := by
      intro E
      refine Set.Finite.of_injOn (f := fun q : QW => q.val)
        (t := {a : Λ | a ∈ QW ∧ Ehom a < E / t + 1})
        ?_ Subtype.val_injective.injOn (hfin (E / t + 1))
      intro q hq
      have hnn : 0 ≤ ℓ q.val - t * Ehom q.val := interior_subset ht ⟨q.val, hQC q.property⟩
      have hle : Ehom q.val ≤ E / t := (le_div_iff₀' htpos).2 ((sub_nonneg.mp hnn).trans hq)
      exact ⟨q.property, hle.trans_lt (lt_add_one _)⟩
    have hp : ∀ q : QW, q ≠ 0 → 0 < (ℓ.comp QW.subtype) q :=
      fun q hq => hpos q.val (hQC q.property) (fun h => hq (Subtype.ext h))
    exact (blowupLatticeEnergyFiniteness QW CXt sGen qGen yGen (ℓ.comp QW.subtype)
      ℓ coord contributes hsne hqne hsC hqC hysum hcoord_QW hcoord_inj hpos hp
      (fun _ => rfl) hneg hfinQW).2.2.2.2.2.2
  · intro ℓ hpos hagree _
    obtain ⟨hp, hfin⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g
      (masterBlowup_left X.over I ▸ ω)
    have hfinQW : ∀ E : ℝ, {q : QW | ℓ q.val ≤ E}.Finite := by
      intro E
      refine (hfin (E + 1)).subset ?_
      intro q hq
      change EW q < E + 1
      rw [← hagree q]
      exact lt_of_le_of_lt hq (lt_add_one E)
    have h := blowupLatticeEnergyFiniteness QW CXt sGen qGen yGen EW ℓ coord contributes
      hsne hqne hsC hqC hysum hcoord_QW hcoord_inj hpos hp hagree hneg hfinQW
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end HodgeAtoms
