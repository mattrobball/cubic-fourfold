module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.torusBorelSign_iterate_seidel
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val

local notation "Index" => {a : ℕ // 0 < a}
set_option quotPrecheck false


/-- The ordered localization with the signs of the bulk expansion: the first end carries the sign of
moving it past the odd letters, and each solution the sign of moving its class past its letters. -/
@[blueprint "HodgeAtoms.seidelSectionCorrelator_signed_word"]
theorem seidelSectionCorrelator_signed_word (k : ℤ) (hk : k = -1 ∨ k = 1) (degree : Index → ℕ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    let β : EquivariantNumericalCurveGroup (W[X, I]).over :=
      masterCocharacterClass X I r hr hcodim g (-k)
    let δ : MasterCurveCoordinate N₁[X.over] → EquivariantNumericalCurveGroup (W[X, I]).over :=
      fun d => (masterCurveCoordinates X.over I r hr hcodim g).symm d
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let res := masterBorelRestrictionHom X.over I g
    let Jn (t : ℕ) (x y : L[X, I]) : Fin 3 → A :=
      ![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[t] (res x).1 * (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[t] (res x).2.1 * (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[t] (res x).2.2 * (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))]
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (bulk : Index → H), (∀ a q, q ≠ degree a → bulk a q = 0) →
      ∀ (a b : H) (na nb : ℕ), (∀ q, q ≠ na → a q = 0) → (∀ q, q ≠ nb → b q = 0) →
      let odd : Index → Bool := fun a => decide (degree a % 2 = 1)
      let Sol (x : H) (nx : ℕ) (q : D[X, I]) (w : List Index) : L[X, I] :=
        ((-1 : A) ^ (nx * w.countP odd)) • borelWordSolution W[X, I] B cor q (w.map bulk) x
      ∀ (d : MasterCurveCoordinate N₁[X.over]), d.cocharacter = 0 → ∀ w : List Index,
      algebraMap P A ((seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).sectionCorrelator
        (-β + δ d)
        (seidelGysinZero k F[X, I]
          (letI := seidelFibreAction 0 F[X, I]
           (torusBorelSign Bool F[X, I])^[w.countP odd]
             (seidelFibreFromLoop 0 F[X, I] (Polynomial.C a))) ::
          w.map (fun j => seidelBulkLift k F[X, I] (bulk j)) ++
          [seidelGysinInfinity k F[X, I] (seidelTransport k F[X, I]
            (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] (Polynomial.C b))))])) =
      ∑ j, ∑ᶠ p : D[X, I] × D[X, I],
        if κ[p.1] + κ[p.2] = d - (MasterCurveCoordinate.mk 0 0 0 (-k) +
            masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) then
          ∑ U : Finset (Fin w.length),
            let l := U.sort (· ≤ ·)
            let r := Uᶜ.sort (· ≤ ·)
            let u := l.map w.get
            let v := r.map w.get
            (((-1 : ℤ) ^ (u.countP odd * v.countP odd) *
              bulkKoszulSign (fun i => (degree (w.get i) : ℤ)) (l ++ r).get : ℤ) : A) *
              Jn (v.countP odd) (Sol a na p.1 u) (Sol b nb p.2 v) j
        else 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro β δ Xf Zn Zp Tf res Jn H B cor hin bulk hbulk a b na nb ha hb odd Sol d hd w
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  let d' : MasterCurveCoordinate N₁[X.over] := d - MasterCurveCoordinate.mk 0 0 0 (-k)
  let ε : ℂ := (-1) ^ (na * w.countP odd)
  let a' : H := (Polynomial.C ε : Polynomial ℂ) • a
  have ha'e : a' = ε • a := by
    change Polynomial.aeval (borelLambda F[X, I] ℂ) (Polynomial.C ε) * a = ε • a
    rw [Polynomial.aeval_C, Algebra.smul_def]
  have ha' : ∀ q, q ≠ na → a' q = 0 := by
    intro q hq
    rw [ha'e]
    change ε • a q = 0
    rw [ha q hq, smul_zero]
  have hd' : d'.cocharacter = k := by
    have h1 := congrArg (fun v => v.2 2) (map_sub (MasterCurveCoordinate.finAddEquiv N₁[X.over]) d
      (MasterCurveCoordinate.mk 0 0 0 (-k)))
    simp only [MasterCurveCoordinate.finAddEquiv_apply] at h1
    change d'.cocharacter = d.cocharacter - (-k) at h1
    rw [h1, hd, zero_sub, neg_neg]
  have goal := seidelWordSection_eq_fixedSum X I r hr hcodim g k hk B cor hin bulk degree hbulk
    a' b na nb ha' hb d' hd' w
  have hsec : seidelWordSection X I r hr hcodim g k d' a' (w.map bulk) b =
      (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).sectionCorrelator
        (-β + δ d)
        (seidelGysinZero k F[X, I]
          (letI := seidelFibreAction 0 F[X, I]
           (torusBorelSign Bool F[X, I])^[w.countP odd]
             (seidelFibreFromLoop 0 F[X, I] (Polynomial.C a))) ::
          w.map (fun j => seidelBulkLift k F[X, I] (bulk j)) ++
          [seidelGysinInfinity k F[X, I] (seidelTransport k F[X, I]
            (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] (Polynomial.C b))))]) := by
    have hC : ∀ x : H, seidelFibreFromLoop 0 F[X, I] (Polynomial.C x) =
        seidelFibrePullback 0 F[X, I] x := by
      intro x
      rw [seidelFibreFromLoop_apply, Polynomial.eval₂_C]
      rfl
    have hcl : (masterCurveCoordinates X.over I r hr hcodim g).symm d' = -β + δ d := by
      refine (map_sub (masterCurveCoordinates X.over I r hr hcodim g).symm d _).trans ?_
      exact (sub_eq_neg_add _ _).trans (congrArg (fun c => -c + δ d)
        (masterCocharacterClass_eq X I r hr hcodim g (-k)).symm)
    rw [seidelWordSection_eq]
    dsimp only
    rw [torusBorelSign_iterate_seidel F[X, I] a na ha 0 (w.countP odd), borelLoopNegateZ_C, hC, hC,
      ha'e, map_smul (seidelFibrePullback 0 F[X, I]), List.map_map]
    exact congrArg (fun c => (seidelVarietyOf k W[X, I]
      (masterTarget_action_coordinates g)).sectionCorrelator c _) hcl
  rw [← hsec, goal, seidelWordFixedSum_eq]
  refine Finset.sum_congr rfl fun j _ => finsum_congr fun p => ?_
  refine if_congr ?_ ?_ rfl
  · rw [show d - (MasterCurveCoordinate.mk 0 0 0 (-k) +
      masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k) =
        d' - masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k from
      (sub_sub _ _ _).symm]
  refine Finset.sum_congr rfl fun U _ => ?_
  let u := (U.sort (· ≤ ·)).map w.get
  let v := (Uᶜ.sort (· ≤ ·)).map w.get
  let sh : ℤ := bulkKoszulSign (fun i => (degree (w.get i) : ℤ))
    (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get
  let Fo := seidelComponentForm X I r hr hcodim g k
  let x := borelWordSolution W[X, I] B cor p.1 (u.map bulk) a
  let y := borelWordSolution W[X, I] B cor p.2 (v.map bulk) b
  change (((-1 : ℤ) ^ (nb * (v.map degree).sum) * sh : ℤ) : A) *
      Fo (borelWordSolution W[X, I] B cor p.1 (u.map bulk) a') y j =
    (((-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh : ℤ) : A) *
      Jn (v.countP odd) (((-1 : A) ^ (na * u.countP odd)) • x) (((-1 : A) ^ (nb * v.countP odd)) • y) j
  have hsol : borelWordSolution W[X, I] B cor p.1 (u.map bulk) a' =
      ((-1 : A) ^ (na * w.countP odd)) • x := by
    refine (borelWordSolution_linear W[X, I] action B cor hin p.1 (u.map bulk) a 0
      (Polynomial.C ε)).2.1.trans ?_
    congr 1
    rw [Polynomial.aeval_C]
    change algebraMap P A (algebraMap ℂ P ((-1) ^ (na * w.countP odd))) = _
    rw [map_pow, map_pow, map_neg, map_neg, map_one, map_one]
  have lin := seidelComponentForm_semilinear X I r hr hcodim g k j
  have l1 : ∀ (n : ℕ) (x y : L[X, I]), Fo (((-1 : A) ^ n) • x) y j = (-1 : A) ^ n * Fo x y j :=
    fun n x y => (lin x 0 y 0 _).2.2.1
  have l2 : ∀ (n : ℕ) (x y : L[X, I]), Fo x (((-1 : A) ^ n) • y) j = (-1 : A) ^ n * Fo x y j := by
    intro n x y
    refine (lin x 0 y 0 _).2.2.2.trans ?_
    rw [map_pow, map_pow, map_neg, map_neg, map_one, map_one]
  obtain ⟨n, hn, hx⟩ := borelWordSolution_mem_degree W[X, I] action B cor hin bulk degree hbulk
    a na ha p.1 u
  have hx' : ((-1 : A) ^ (na * u.countP odd)) • x ∈ localizedBorelLoopDegree F[X, I] ℂ n := by
    rcases neg_one_pow_eq_or A (na * u.countP odd) with h | h
    · rw [h, one_smul]
      exact hx
    · have hneg : ((-1 : A) ^ (na * u.countP odd)) • x = -x :=
        (congrArg (fun c : A => c • x) h).trans (neg_one_smul A x)
      rw [hneg]
      exact neg_mem hx
  have par := seidelComponentForm_parity X I r hr hcodim g k (v.countP odd)
    (na + (u.map degree).sum) n (((-1 : A) ^ (na * u.countP odd)) • x)
    (((-1 : A) ^ (nb * v.countP odd)) • y) hn hx' j
  rw [show Jn (v.countP odd) (((-1 : A) ^ (na * u.countP odd)) • x)
    (((-1 : A) ^ (nb * v.countP odd)) • y) j =
      (-1 : A) ^ ((na + (u.map degree).sum) * v.countP odd) *
        Fo (((-1 : A) ^ (na * u.countP odd)) • x) (((-1 : A) ^ (nb * v.countP odd)) • y) j from par,
    hsol, l1, l1, l2]
  exact word_split_signs degree u v na nb (w.countP odd) sh (Fo x y j) (word_countP_split odd w U)

end HodgeAtoms
