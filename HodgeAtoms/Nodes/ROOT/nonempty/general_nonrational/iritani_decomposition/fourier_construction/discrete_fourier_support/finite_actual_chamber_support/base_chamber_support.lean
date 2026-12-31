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
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms.tangent.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_mode_pole_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_pole_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_chamber_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.neg_shift_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.pos_shift_mem

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop HodgeAtoms.Stack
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
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Let `f = M_W(θ)v` for the actual equivariant descendant fundamental solution of
the master space `W` and a class `v`; each coefficient of `f` is the expansion at
`z = ∞` of an element of the localized Givental space.
Each degree and mode is evaluated by restricting to `X`, applying the finite
normal multiplier and translation for `𝒮^{-k}`, and taking the regular
Kirwan value at `λ = 0`. Every nonzero mode has exponent in the actual
`X` chamber and only finitely many pairs contribute below a bound for an
interior dual-cone energy. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_chamber_support"]
theorem baseChamberSupport (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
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
    let FX := ComplexPoint X.over
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX : AddSubmonoid Λ := lat.2.1.2.1
    let exponent (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • (0, ![-1, 0, 1])
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X.over c) →
      let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)
      let isMode (d : D) (m : J →₀ ℕ) (k : ℤ) (value : ModeValue) : Prop :=
        ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
          BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) ∧
          RegularFixedDivisorKirwanValue FX 0
            ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ))
              units (-k)).1.1 * localizedBorelTranslate FX (fun _ _ => rfl) (-k)
                ((masterBorelRestrictionHom X.over I g w).1)) value
      let contributes (d : D) (k : ℤ) : Prop :=
        ∃ (m : J →₀ ℕ) (value : ModeValue), isMode d m k value ∧ ∃ n, value.coeff n ≠ 0
      (∀ d m k, Nonempty {value : ModeValue // isMode d m k value}) ∧
      (∀ d k, contributes d k → exponent d k ∈ CX) ∧
      ∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CX, l ≠ 0 → 0 < ℓ l) →
        ℓ ∈ @interior _
          (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
          {e | ∀ c : CX, 0 ≤ e c.val} → ∀ E : ℝ,
        {q : D × ℤ | ℓ (exponent q.1 q.2) ≤ E ∧ contributes q.1 q.2}.Finite := by
  intro W D Wpt HT A B cor hB J _ bulk odd v vOdd coeff FX Λ lat CX exponent
    units hunits ModeValue isMode contributes
  classical
  let : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over := masterTargetModObj g
  have hsym : ∀ (e : D), e ≠ 0 → ∀ (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
      PureDegree p x → PureDegree q y →
      cor e k (pre ++ x :: y :: post) =
        ((-1 : A) ^ (p * q)) • cor e k (pre ++ y :: x :: post) := fun e _ k pre post x y p q =>
    correlator_adjacent_of_mixed_swap W (exists_mixed_stage_marking_swap W)
      B cor hB e k pre post x y p q
  have hpole : ∀ d k, contributes d k → 0 < k →
      ∃ e : lat.2.1.1, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) =
        (0, ![k, -k, 0]) + e.val := by
    rintro d k ⟨m, value, ⟨w, hw, hreg⟩, n, hn⟩ hk
    have hne : value ≠ 0 := by
      rintro rfl
      exact hn rfl
    have h := basePoleOfNegativeMultiplier X.over units hunits
      ((masterBorelRestrictionHom X.over I g w).1) (-k) (by omega) k value hreg hne
    obtain ⟨u, hu, _, _, _, _, hs⟩ :=
      masterRationalityPoleSupport X I r hr codimension g B cor hB bulk odd v vOdd d m
    have hwu : w = u := borelLoopExpansionAtInfinity_eq_of_same Wpt ℂ hw hu
    have hkZ : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
    have hkC : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast hkZ
    rw [hwu, neg_smul, ← sub_eq_add_neg] at h
    have hs' := hs k.toNat (Int.pos_iff_toNat_pos.mp hk)
    rw [hkC, hkZ] at hs'
    exact hs' h
  refine ⟨?_, ?_, baseChamberFiniteness X I r hr codimension g contributes hpole⟩
  · intro d m k
    obtain ⟨w, hw, _⟩ :=
      masterRationalityPoleSupport X I r hr codimension g B cor hB bulk odd v vOdd d m
    obtain ⟨n, f, hf, heq⟩ :=
      baseTangentSum_of_positive_symmetry X I r hr codimension g B cor hB hsym
        bulk odd v vOdd d m w hw
    have hpf : FixedDivisorBorelPartialFractions FX
        (fun j => -masterNormalFactorX X.over (j.val : ℤ))
        ((masterBorelRestrictionHom X.over I g w).1) := by
      let res := masterBorelRestrictionHom X.over I g
      have hsum : (res w).1 = ∑ i, (res (f i)).1 :=
        (congrArg Prod.fst ((congrArg res heq).trans (map_sum res f Finset.univ))).trans
          Prod.fst_sum
      rw [hsum]
      exact fixedDivisorBorelPartialFractions_finset_sum FX _ Finset.univ
        (fun i => (masterBorelRestrictionHom X.over I g (f i)).1)
        (fun i _ => baseFixedDivisorShiftedPoleExpansion X I r hr codimension g d (f i) (hf i))
    obtain ⟨value, hreg⟩ := baseModeValueExists X.over units hunits
      ((masterBorelRestrictionHom X.over I g w).1) hpf k
    exact ⟨⟨value, w, hw, hreg⟩⟩
  · intro d k hc
    by_cases hk : k ≤ 0
    · have hd : lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) ∈ lat.2.1.1 := by
        have hcoords := (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension
          ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2
        rw [hcoords]
        exact AddSubmonoid.mem_map.mpr ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
      exact baseChamberNegShiftMem X I r hr codimension g _ hd k hk
    · have hpos : 0 < k := by omega
      obtain ⟨e, he⟩ := hpole d k hc hpos
      exact baseChamberPosShiftMem X I r hr codimension g d k hpos ⟨e.val, e.property, he⟩

end HodgeAtoms
