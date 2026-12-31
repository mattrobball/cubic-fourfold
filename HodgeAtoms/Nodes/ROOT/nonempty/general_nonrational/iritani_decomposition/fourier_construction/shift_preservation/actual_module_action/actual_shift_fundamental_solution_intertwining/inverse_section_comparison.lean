module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_test_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_empty.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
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

/-- Separate the normalized inverse pairing test into a localization
identity on represented classes and vanishing on the remaining classes. -/
theorem masterLocalizedSeidelKernel_inverse_iff
    (ω : AmpleRealDivisorClass (W[X, I]).scheme) :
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
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    let coord (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let δ (j : Fin 3) : MasterCurveCoordinate N₁[X.over] := MasterCurveCoordinate.mk 0 0 0 (-1) + masterSectionClass (label j) 1

    let exp (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let res := masterBorelRestrictionHom X.over I g
    let J (n : ℕ) (x y : L[X, I]) : Fin 3 → A :=
      ![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[n] (res x).1 * 1 *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) 1
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[n] (res x).2.1 * ((Zp 0 * Zp (-1))⁻¹).val.val *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) 1
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[n] (res x).2.2 * ((Tf 0 * Tf (-1))⁻¹).val.val *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) 1
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))]
    let KM (p : loop[X, I]) (q : D[X, I]) (m : BulkMonomial[degree]) :=
      equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
        degree bulk hbulk q (exp m) (borelLoopToRational F[X, I] p)
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β : EquivariantNumericalCurveGroup (W[X, I]).over :=
      masterCocharacterClass X I r hr hcodim g (-1)
    let ordinary (e : D[X, I]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm (coord e)
    let E := seidelVarietyOf 1 W[X, I] (masterTarget_action_coordinates g)
    let Q := masterLocalizedPairing X I r hr hcodim g
    (∀ a b : BorelCohomologyRing F[X, I] ℂ,
      Q (borelLoopToRational F[X, I] (Polynomial.C a))
          (borelLoopToRational F[X, I] (Polynomial.C b)) =
        algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose a b))) →
    ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (p p' : loop[X, I]),
      let sec := -β + ordinary q - ordinary (masterRationalInfinityLine X I r hr hcodim g)
      let val := algebraMap P A
        (seidelSectionCoefficient E bulk (fun a => decide (degree a % 2 = 1)) sec
          (exp mb) (seidelFibreFromLoop 0 F[X, I] p)
          (seidelTransport 1 F[X, I]
            (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] p'))))
      let total : A :=
        ∑ j, ∑ᶠ t : (BulkMonomial[degree] × BulkMonomial[degree]) × (D[X, I] × D[X, I]),
          if exp t.1.1 + exp t.1.2 = exp mb ∧ coord t.2.1 + coord t.2.2 =
              coord q - coord (masterRationalInfinityLine X I r hr hcodim g) - δ j then
            (bulkKoszulSign (fun i => (degree i : ℤ))
              ((exp t.1.1).toMultiset.sort (· ≤ ·) ++
                (exp t.1.2).toMultiset.sort (· ≤ ·)).get : A) *
            J t.1.2.2.card (KM p t.2.1 t.1.1) (KM p' t.2.2 t.1.2) j
          else 0
      Q (masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk true q mb
        (borelLoopToRational F[X, I] p))
        (localizedBorelLoopFlip F[X, I] (borelLoopToRational F[X, I] p')) =
      bulkPairingConvolution degree Q
        ((localizedBorelLoopParity F[X, I]).toLinearMap.restrictScalars ℂ)
        (localizedBorelLoopFlip F[X, I]).toLinearMap
        (masterRationalShiftComp X I r hr hcodim g degree (-1) (KM p)) (KM p') q mb ↔
      ((∃ ε, E.IsSectionClass ε sec) → val = total) ∧
      ((¬ ∃ ε, E.IsSectionClass ε sec) → total = 0) := by
  classical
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
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  refine fun hc q mb p p' => ?_
  dsimp only
  rw [masterLocalizedSeidelKernel_inverse_test X I r hr hcodim g degree bulk hbulk hc q mb p p',
    masterRationalShiftComp_neg_one_integrals X I r hr hcodim g ω degree,
    (homogeneousParameterTranslationAlgEquiv ℂ (-1)).injective.eq_iff]
  constructor
  · intro he
    refine ⟨fun _ => he, fun hn => ?_⟩
    rw [← he, seidelSectionCoefficient_eq_zero_of_no_section _ _ _ _ _ _ _ hn, map_zero]
  · rintro ⟨hy, hn⟩
    refine Classical.byCases hy fun h => ?_
    rw [hn h, seidelSectionCoefficient_eq_zero_of_no_section _ _ _ _ _ _ _ h, map_zero]

end HodgeAtoms
