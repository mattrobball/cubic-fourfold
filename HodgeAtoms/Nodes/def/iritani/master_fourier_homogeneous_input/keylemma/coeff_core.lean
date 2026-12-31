module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.antidiag
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.term_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.term

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)



theorem masterFourierHat_coeff_core (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A))
        (hhom : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1))
        (hfin : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite)
        (hbulk : ∀ a q, q ≠ degI a →
            (((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) q = 0)
        (B : H ≃ₗ[A] Module.Dual A H)
        (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          ℕ → List H → Module.Dual A H),
        GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
        letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap
          (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
            (show AmpleRealDivisorClass (W[X.over,I]).left from
              (masterBlowup_left X.over I).symm ▸ ω))
        ∀ (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (m : J →₀ ℕ) (hm : monomialOddSquarefree e degI m),
  gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
        (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
          TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω))).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degI d (monomialEquiv e degI ⟨m, hm⟩)
        ((equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
          (masterTarget_action_coordinates g) (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω)) degI (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω))).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degI) (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin))) =
      ∑ e_1 ∈ Finset.antidiagonal d, ∑ pI ∈ Finset.antidiagonal (monomialEquiv e degI ⟨m, hm⟩).1,
        ∑ s ∈ (monomialEquiv e degI ⟨m, hm⟩).2.powerset,
          oddMonomialSign degI ((monomialEquiv e degI ⟨m, hm⟩).2 \ s) s •
            equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
              (masterTarget_action_coordinates g) degI (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk e_1.1
              (bulkIndexExponent (pI.1, s))
              (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
                (⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ :
                  TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ)
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
                (novikovCurveDegree (masterEquivariantTarget X I))
                ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω))).comp
                  (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
                degI e_1.2 (pI.2, (monomialEquiv e degI ⟨m, hm⟩).2 \ s) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from (show AmpleRealDivisorClass (W[X.over,I]).left from (masterBlowup_left X.over I).symm ▸ ω))).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degI) (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin))) := by
  intro F A H J D b degree hb e degI w p hhom hfin hbulk B cor hB d m hm
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : ModObj (T').X (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  set ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme :=
    (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω)) with hωY
  letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωY
  set mb := monomialEquiv e degI ⟨m, hm⟩ with hmb
  set hat := masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin with hhat
  set incl := rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
    (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
    (novikovCurveDegree (masterEquivariantTarget X I))
    ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
    degI with hincl
  set bulkI : {a : ℕ // 0 < a} → BorelCohomologyRing F ℂ :=
    fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1 with hbulkI
  exact (equivariantFundamentalSolutionEquiv_apply (masterEquivariantTarget X I)
    (masterTarget_action_coordinates g) ωY degI bulkI hbulk (incl hat)) ▸
    equivariantFundamentalSolutionOperator_coeff (masterEquivariantTarget X I)
    (masterTarget_action_coordinates g) ωY degI bulkI hbulk (incl hat) d mb

end HodgeAtoms
