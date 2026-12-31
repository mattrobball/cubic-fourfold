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

import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelBulkShuffle_extract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelBulkShuffle_partition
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


/-- For arbitrary ordered end evaluations, extracting a bulk coefficient of the signed sum over subsets of marked positions gives the sum over bulk and effective degree splittings of the paired extracted end coefficients. The parity operator on the zero end is iterated once per odd infinity coordinate. -/
theorem seidelOrderedBulkShuffle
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
      ∀ (s : ∀ j, LocH(F j)) (mb : BulkIdx) (d : C)
        (ends : ∀ j : Fin 3, Bool → D → List Index → LocH(F j)),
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
      let terms (j : Fin 3) (t : (BulkIdx × BulkIdx) × (D × D)) : A :=
        if bulkExp t.1.1 + bulkExp t.1.2 = bulkExp mb ∧ coord t.2.1 + coord t.2.2 = d - δ j then
          let sgn : ℤ := bulkKoszulSign (fun a => (deg a : ℤ))
            ((bulkExp t.1.1).toMultiset.sort (· ≤ ·) ++ (bulkExp t.1.2).toMultiset.sort (· ≤ ·)).get
          let c₀ := (signF j)^[t.1.2.2.card] (classes j false t.1.1 t.2.1)
          (sgn : A) * localizedFixedBorelIntegral (An(F j)) (2 * dim j) (orient j)
            (c₀ * s j * classes j true t.1.2 t.2.2)
        else 0
      descendantBulkCoefficient odd (bulkExp mb) wordSum =
        ∑ j, ∑ᶠ t, terms j t := by
  intro Y hT D label F i E β N C coord δ points cmp act cont action fixed dim smooth haus compact
    betti manifolds orient deg odd BulkIdx bulkExp signF s mb d ends wordSum classes terms
  classical
  let _ := haus
  let _ := compact
  let _ : ∀ j, ChartedSpace (Fin (dim j) → ℂ) (An(F j)) := fun j => (cmp (F j)).chartedSpace
  let _ := manifolds
  let _ : ∀ j, ChartedSpace (Fin (2 * dim j) → ℝ) (An(F j)) := fun j => complexChartRealCharts (dim j) (An(F j))
  let trace (j : Fin 3) := localizedFixedBorelIntegral (An(F j)) (2 * dim j) (orient j)
  let K (j : Fin 3) (p : D × D) (n : ℕ) (u v : List Index) :=
    trace j ((signF j)^[n] (ends j false p.1 u) * s j * ends j true p.2 v)
  let ev (j : Fin 3) (p : D × D) (w : List Index) :=
    ∑ U : Finset (Fin w.length),
      let l := U.sort (· ≤ ·)
      let r := Uᶜ.sort (· ≤ ·)
      let u := l.map w.get
      let v := r.map w.get
      let sh := bulkKoszulSign (fun i => (deg (w.get i) : ℤ)) (l ++ r).get
      let z := (-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh
      (z : A) * K j p (v.countP odd) u v
  let term (j : Fin 3) (x : BulkIdx × BulkIdx) (p : D × D) :=
    let sgn := bulkKoszulSign (fun a => (deg a : ℤ))
      ((bulkExp x.1).toMultiset.sort (· ≤ ·) ++ (bulkExp x.2).toMultiset.sort (· ≤ ·)).get
    (sgn : A) * trace j ((signF j)^[x.2.2.card] (classes j false x.1 p.1) * s j * classes j true x.2 p.2)
  refine seidelBulkShuffle_extract odd (bulkExp mb)
    (fun x : BulkIdx × BulkIdx => bulkExp x.1 + bulkExp x.2 = bulkExp mb)
    (fun j (p : D × D) => coord p.1 + coord p.2 = d - δ j)
    (seidelBulkSplit_finite degree mb)
    (fun j => seidelEffectiveCurveSplit_finite X I r hr hcodim g (d - δ j)) ev term ?_
  intro j p _
  refine (seidelBulkShuffle_partition degree mb (K j p)).trans (finsum_congr fun x => ?_)
  refine if_congr Iff.rfl ?_ rfl
  let n := x.2.2.card
  let parityMap : Module.End A (LocH(F j)) := signF j
  let B (u : LocH(F j)) := ((trace j).comp (LinearMap.mulLeft A (parityMap^[n] u * s j))).restrictScalars ℚ
  let L := ((trace j).comp ((LinearMap.mulRight A (classes j true x.2 p.2)).comp
    ((LinearMap.mulRight A (s j)).comp (parityMap ^ n)))).restrictScalars ℚ
  have hL := descendantBulkCoefficient_map L odd (bulkExp x.1) (ends j false p.1)
  have hS : ∀ u, (parityMap ^ n) u = parityMap^[n] u := Module.End.pow_apply parityMap n
  have heq : descendantBulkCoefficient odd (bulkExp x.1)
      (fun u => descendantBulkCoefficient odd (bulkExp x.2) (K j p n u)) =
      trace j (parityMap^[n] (classes j false x.1 p.1) * s j * classes j true x.2 p.2) := by
    rw [← hS]
    refine Eq.trans ?_ hL.symm
    apply congrArg (descendantBulkCoefficient odd (bulkExp x.1))
    funext u
    refine (descendantBulkCoefficient_map (B (ends j false p.1 u)) odd
      (bulkExp x.2) (ends j true p.2)).symm.trans ?_
    change trace j (parityMap^[n] (ends j false p.1 u) * s j * classes j true x.2 p.2) =
      trace j ((parityMap ^ n) (ends j false p.1 u) * s j * classes j true x.2 p.2)
    rw [hS]
  exact congrArg (fun y : A => (bulkKoszulSign (fun i => (degree i : ℤ))
    ((bulkExp x.1).toMultiset.sort (· ≤ ·) ++ (bulkExp x.2).toMultiset.sort (· ≤ ·)).get : A) * y) heq

end HodgeAtoms
