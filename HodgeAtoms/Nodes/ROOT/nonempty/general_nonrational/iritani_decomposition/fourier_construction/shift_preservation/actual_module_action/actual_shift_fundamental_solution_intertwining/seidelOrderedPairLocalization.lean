module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.signed_word_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelOrderedSeries_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelOrderedNative_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelOrderedEndExtraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_native_integral
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import Mathlib.Algebra.Ring.Parity
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "LocH(" V ")" => (HomogeneousParameterLocalization ℂ) ⊗[ℚ] OrdinaryCohomologyRing (An(V)) ℚ

local notation "Index" => {a : ℕ // 0 < a}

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
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "P" => MvPolynomial Bool ℂ


/-- For a represented ordinary section and a fixed bulk multiset, one system of ordered end evaluations has the required native images after bulk extraction and computes the localized section correlator on every ordering of this multiset by splitting its marked positions between the two fibres. The sign includes the odd crossings between the two blocks and the parity action on the zero end. -/
theorem seidelOrderedPairLocalization
    (k : ℤ) (hk : k = -1 ∨ k = 1) :
    let Y := masterEquivariantTarget X I
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) := masterTargetMulAction g
    letI : ModObj (T).X Y.over := g.action
    letI := masterTargetModObj g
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
    let hT : IsSplitTorusOver T := ⟨Fin 1, inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let D := effectiveNumericalCurveClasses Y.structureMap
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let F (j : Fin 3) := (seidelMasterComponent g (label j)).1
    let i (j : Fin 3) : F j ⟶ Y.over := (seidelMasterComponent g (label j)).2
    let E := seidelVarietyOf k Y (masterTarget_action_coordinates g)
    let β := masterCocharacterClass X I r hr hcodim g (-k)
    let N := oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
    let C := MasterCurveCoordinate N
    let coord (d : D) : C := (MasterCurveCoordinate.finAddEquiv N).symm
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let δ (j : Fin 3) : C := MasterCurveCoordinate.mk 0 0 0 (-k) + masterSectionClass (label j) k
    let points (V : Over S) := (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
    let cmp (V : Over S) := IsHomeomorph.homeomorph (points V) (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
    ∀ realizedAction : MulAction ℂˣ (An(Y.over)),
    letI := realizedAction
    ∀ continuousAction : ContinuousSMul ℂˣ (An(Y.over)),
    letI := continuousAction
    ∀ (action : ∀ (t : ℂˣ) (x : An(Y.over)), (cmp Y.over).symm (t • x) = t • (cmp Y.over).symm x)
      (fixed : ∀ (j : Fin 3) (t : ℂˣ) (x : An(F j)),
        t • (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map (i j))) x =
          (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map (i j))) x),
    ∀ (dim : Fin 3 → ℕ) (smooth : ∀ j, SmoothOfRelativeDimension (dim j) (F j).hom)
      (hausdorff : ∀ j, T2Space (An(F j))) (compact : ∀ j, CompactSpace (An(F j)))
      (finiteBetti : ∀ (j : Fin 3) (q : ℕ), Module.Finite ℚ (Cohomology ℚ (An(F j)) q : Type)),
    letI := smooth
    letI := hausdorff
    letI := compact
    letI := finiteBetti
    letI : ∀ j, ChartedSpace (Fin (dim j) → ℂ) (An(F j)) := fun j => (cmp (F j)).chartedSpace
    ∀ manifolds : ∀ j, IsManifold 𝓘(ℂ, Fin (dim j) → ℂ) ω (An(F j)),
    letI := manifolds
    letI : ∀ j, ChartedSpace (Fin (2 * dim j) → ℝ) (An(F j)) := fun j => complexChartRealCharts (dim j) (An(F j))
    let orient (j : Fin 3) := complexChartTauOrientationData (dim j) (An(F j))
    let native (j : Fin 3) {V : Over S} (h : F j = V) (c : LocH(F j)) :=
      letI : MulAction ℂˣ (ComplexPoint V) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V))
      letI := trivialTorusAction_continuousSMul (ComplexPoint V)
      let f := (points (F j)).comp (Point.continuousMap (eqToHom h.symm))
      complexifyFixedBorelCoefficients (ComplexPoint V) (fun _ _ => rfl)
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A c)
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let eulerSpec (e s : ∀ j, LocH(F j)) :=
      native 0 (seidelMasterComponent_scheme g .X) (e 0) = (Xf 0).val.val ∧
      native 1 (seidelMasterComponent_scheme g .Z) (e 1) = ((Zn 0) * (Zp 0)).val.val ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (e 2) = (Tf 0).val.val ∧
      native 0 (seidelMasterComponent_scheme g .X) (s 0) = (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) ∧
      native 1 (seidelMasterComponent_scheme g .Z) (s 1) = (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (s 2) = (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val)
    let res := masterBorelRestrictionHom X.over I g
    let atZero (c : ∀ j, LocH(F j)) (x : L[X, I]) :=
      native 0 (seidelMasterComponent_scheme g .X) (c 0) = (res x).1 ∧
      native 1 (seidelMasterComponent_scheme g .Z) (c 1) = (res x).2.1 ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (c 2) = (res x).2.2
    let atInf (c : ∀ j, LocH(F j)) (y : L[X, I]) :=
      native 0 (seidelMasterComponent_scheme g .X) (c 0) =
        localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
          (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1) ∧
      native 1 (seidelMasterComponent_scheme g .Z) (c 1) =
        localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
          (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1) ∧
      native 2 (seidelMasterComponent_scheme g .Xt) (c 2) =
        localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
          (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2)
    ∀ e s, eulerSpec e s →
      ∀ (a b : BorelCohomologyRing F[X, I] ℂ) (na nb : ℕ),
      (∀ j, j ≠ na → a j = 0) → (∀ j, j ≠ nb → b j = 0) →
      let α₀ := seidelFibreFromLoop 0 F[X, I] (Polynomial.C a)
      let αInf := seidelTransport k F[X, I]
        (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] (Polynomial.C b)))
      let deg := degree
      let odd : {a : ℕ // 0 < a} → Bool := fun a => decide (deg a % 2 = 1)
      let BulkIdx := (({a : {n : ℕ // 0 < n} // Even (deg a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (deg a)})
      let bulkExp (m : BulkIdx) : {a : ℕ // 0 < a} →₀ ℕ := bulkIndexExponent (d := deg) m
      let signF (j : Fin 3) : LocH(F j) →ₗ[A] LocH(F j) :=
        LinearMap.baseChange A (DirectSum.lmap (R := ℚ)
          (fun q : ℕ => ((-1 : ℚ) ^ q) • LinearMap.id (R := ℚ)
            (M := ((TopCat.of (An(F j))).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q : Type))))
      ∀ (mb : BulkIdx) (d : C), d.cocharacter = 0 →
      let ordinary : EquivariantNumericalCurveGroup Y.over := (masterCurveCoordinates X.over I r hr hcodim g).symm d
      let sec := -β + ordinary
      (∃ ε, E.IsSectionClass ε sec) →
      ∃ ends : ∀ j : Fin 3, Bool → D → List Index → LocH(F j),
      let wordSum (w : List Index) : A :=
        ∑ j : Fin 3, ∑ᶠ p : D × D,
          if coord p.1 + coord p.2 = d - δ j then
            ∑ U : Finset (Fin w.length),
              let l := U.sort (· ≤ ·)
              let r := Uᶜ.sort (· ≤ ·)
              let u := l.map w.get
              let v := r.map w.get
              let sh := bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get
              let z := (-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh
              (z : A) * localizedFixedBorelIntegral (An(F j)) (2 * dim j) (orient j)
                ((signF j)^[v.countP odd] (ends j false p.1 u) * s j * ends j true p.2 v)
          else 0
      let classes j side m q := descendantBulkCoefficient odd (bulkExp m) (ends j side q)
      (let KM (p : loop[X, I]) (q : D) (m : BulkIdx) :=
        equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
          degree bulk hbulk q (bulkExp m) (borelLoopToRational F[X, I] p)
      ∀ (mb : BulkIdx) (d : D),
        atZero (fun j => classes j false mb d) (KM (Polynomial.C a) d mb) ∧
        atInf (fun j => classes j true mb d) (KM (Polynomial.C b) d mb)) ∧
      ∀ w : List Index, (w : Multiset Index) = (bulkExp mb).toMultiset →
        algebraMap (MvPolynomial Bool ℂ) A (
          E.sectionCorrelator sec
          (seidelGysinZero k (ComplexPoint Y.over)
            (letI := seidelFibreAction 0 (ComplexPoint Y.over)
             ((torusBorelSign Bool (ComplexPoint Y.over))^[w.countP odd]) α₀) ::
            w.map (fun j => seidelBulkLift k (ComplexPoint Y.over) (bulk j)) ++
            [seidelGysinInfinity k (ComplexPoint Y.over) αInf])) = wordSum w := by
  intro Y hT D label F i E β N C coord δ points cmp act cont action fixed dim smooth haus compact
    betti manifolds orient native Xf Zn Zp Tf eulerSpec res atZero atInf e s hs
    a b na nb ha hb α₀ αInf deg odd BulkIdx bulkExp signF mb d hd ordinary sec hsec
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := masterTargetModObj g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  letI : Module ℚ L[X, I] := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨B, cor, geom⟩ := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2
  -- the ordered solution with the sign of moving its class past its letters
  let Sol (x : BorelCohomologyRing F[X, I] ℂ) (nx : ℕ) (q : D[X, I]) (w : List Index) : L[X, I] :=
    ((-1 : A) ^ (nx * w.countP odd)) • borelWordSolution W[X, I] B cor q (w.map bulk) x
  have sgn : ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (n : ℕ) (x : M),
      ((-1 : R) ^ n) • x = ((-1 : ℤ) ^ n) • x := by
    intro R M _ _ _ n x
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul]
  have expansion : ∀ (x : BorelCohomologyRing F[X, I] ℂ) (nx : ℕ) (q : D[X, I]) (w : List Index),
      BorelLoopExpansionAtInfinity F[X, I] ℂ (Sol x nx q w) fun i =>
        if i = 0 then (if q = 0 ∧ w = [] then x else 0)
        else if i < 0 ∧ ¬ (q = 0 ∧ w = []) then
          ((-1 : Polynomial ℂ) ^ (if nx % 2 = 1 then w.countP odd else 0)) •
            B.symm (cor q ((-i).toNat - 1) (x :: w.map bulk))
        else 0 := by
    intro x nx q w
    have h := borelLoopExpansionAtInfinity_zsmul F[X, I] ℂ ((-1 : ℤ) ^ (nx * w.countP odd))
      (borelWordSolution_expansion W[X, I] (masterTarget_action_coordinates g) B cor geom q
        (w.map bulk) x)
    have hS : Sol x nx q w = ((-1 : ℤ) ^ (nx * w.countP odd)) •
        borelWordSolution W[X, I] B cor q (w.map bulk) x := by
      simp only [Sol]
      generalize borelWordSolution W[X, I] B cor q (w.map bulk) x = z
      rcases Nat.even_or_odd (nx * w.countP odd) with h | h
      · have l : ((-1 : A) ^ (nx * w.countP odd)) • z = z :=
          (congrArg (fun c : A => c • z) h.neg_one_pow).trans (one_smul A z)
        have r : ((-1 : ℤ) ^ (nx * w.countP odd)) • z = z :=
          (congrArg (fun c : ℤ => c • z) h.neg_one_pow).trans (one_zsmul z)
        exact l.trans r.symm
      · have l : ((-1 : A) ^ (nx * w.countP odd)) • z = -z :=
          (congrArg (fun c : A => c • z) h.neg_one_pow).trans (neg_one_smul A z)
        have r : ((-1 : ℤ) ^ (nx * w.countP odd)) • z = -z :=
          (congrArg (fun c : ℤ => c • z) h.neg_one_pow).trans (neg_one_zsmul z)
        exact l.trans r.symm
    have hpow : ((-1 : Polynomial ℂ) ^ (if nx % 2 = 1 then w.countP odd else 0)) =
        (-1 : Polynomial ℂ) ^ (nx * w.countP odd) := by
      apply neg_one_pow_congr
      by_cases hx : nx % 2 = 1
      · have hx' : ¬ Even nx := by rw [Nat.even_iff]; omega
        rw [if_pos hx, Nat.even_mul]
        exact ⟨Or.inr, fun h => h.resolve_left hx'⟩
      · have hx' : Even nx := by rw [Nat.even_iff]; omega
        rw [if_neg hx, Nat.even_mul]
        exact ⟨fun _ => Or.inl hx', fun _ => Even.zero⟩
    rw [hS]
    refine Eq.mp (congrArg _ (funext fun i => ?_)) h
    have hnil : (q = 0 ∧ w.map bulk = []) ↔ (q = 0 ∧ w = []) :=
      and_congr_right fun _ => List.map_eq_nil_iff
    rw [borelWordCoefficient_apply, hpow]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_pos h0]
      by_cases hw : q = 0 ∧ w = []
      · rw [if_pos (hnil.mpr hw), if_pos hw, hw.2, List.countP_nil, Nat.mul_zero, pow_zero]
        exact one_zsmul x
      · rw [if_neg fun h => hw (hnil.mp h), if_neg hw]
        exact zsmul_zero _
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : i < 0 ∧ ¬ (q = 0 ∧ w = [])
      · rw [if_pos ⟨h1.1, fun h => h1.2 (hnil.mp h)⟩, if_pos h1]
        exact (sgn _ _).symm
      · rw [if_neg fun h => h1 ⟨h.1, fun h' => h.2 (hnil.mpr h')⟩, if_neg h1]
        exact zsmul_zero _
  have series : ∀ (x : BorelCohomologyRing F[X, I] ℂ) (nx : ℕ), (∀ i, i ≠ nx → x i = 0) →
      ∀ (q : D[X, I]) (m : Index →₀ ℕ), descendantBulkCoefficient odd m (Sol x nx q) =
        equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
          degree bulk hbulk q m (borelLoopToRational F[X, I] (Polynomial.C x)) :=
    fun x nx hx q m => seidelOrderedSeries_sum X I g degree bulk hbulk x nx hx (Sol x nx)
      ⟨B, cor, geom, expansion x nx⟩ q m
  have lift := seidelOrderedNative_lift X I r hr hcodim g k act cont action fixed dim smooth haus
    compact betti manifolds
  choose c₀ c₁ h₀ h₁ using fun (q : D[X, I]) (w : List Index) => lift (Sol a na q w) (Sol b nb q w)
  refine ⟨fun j side q w => cond side (c₁ q w j) (c₀ q w j), fun mb d => ?_, fun w _ => ?_⟩
  · have ex := seidelOrderedEndExtraction X I r hr hcodim g k act cont action fixed dim smooth haus
      compact betti manifolds odd (bulkExp mb) (fun j side w => cond side (c₁ d w j) (c₀ d w j))
      (Sol a na d) (Sol b nb d) (fun w => ⟨h₀ d w, h₁ d w⟩)
    rw [series a na ha, series b nb hb] at ex
    exact ex
  · have integrate := seidelNativeComponentIntegral X I r hr hcodim g k hk act cont action fixed dim
      smooth haus compact betti manifolds e s hs
    refine (seidelSectionCorrelator_signed_word X I r hr hcodim g k hk degree B cor geom bulk hbulk
      a b na nb ha hb d hd w).trans ?_
    refine Finset.sum_congr rfl fun j _ => finsum_congr fun p => if_congr Iff.rfl ?_ rfl
    refine Finset.sum_congr rfl fun U _ => ?_
    exact congrArg (fun z : A => _ * z) (integrate _ _ _ _
      (h₀ p.1 ((U.sort (· ≤ ·)).map w.get)) (h₁ p.2 ((Uᶜ.sort (· ≤ ·)).map w.get))
      (((Uᶜ.sort (· ≤ ·)).map w.get).countP odd) j).symm

end HodgeAtoms
