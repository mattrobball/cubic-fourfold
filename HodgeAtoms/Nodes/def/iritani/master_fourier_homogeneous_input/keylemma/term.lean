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
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma.hat_pow
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution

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

/-- The polynomial loop term of a scalar polynomial times a homogeneous class,
as a polynomial Borel loop. -/
noncomputable abbrev masterFourierLoopTerm {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    (x : BorelCohomologyRing Y ℂ) (c : Polynomial ℂ) (t : ℕ) :
    BorelLoopCohomologyRing Y ℂ :=
  Polynomial.C (c • x) * Polynomial.X ^ t

/-- The polynomial loop term is the constant polynomial of the scaled class times
the loop parameter power. -/
theorem masterFourierLoopTerm_eq {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    (x : BorelCohomologyRing Y ℂ) (c : Polynomial ℂ) (t : ℕ) :
    masterFourierLoopTerm x c t = Polynomial.C (c • x) * Polynomial.X ^ t := by
  unfold masterFourierLoopTerm
  rfl

theorem masterFourierHat_term_expansion (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    letI : MulAction ℂˣ F :=
      (inferInstanceAs (MulAction ℂˣ (ComplexPoint W[X.over,I])) : MulAction ℂˣ F)
    letI : ContinuousSMul ℂˣ F :=
      (inferInstanceAs (ContinuousSMul ℂˣ (ComplexPoint W[X.over,I])) : ContinuousSMul ℂˣ F)
    ∀ (e1 : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
      (u v : J →₀ ℕ),
      (∀ j, decide (degI (e j) % 2 = 1) = true → v j ≤ 1) →
      ∀ (term : Fin N × ℕ) (c : Polynomial ℂ),
      @BorelLoopExpansionAtInfinity F _ (inferInstanceAs (MulAction ℂˣ F)) (inferInstanceAs (ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]))) ℂ _
        (equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
          (masterTarget_action_coordinates g) degI (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk e1 (v.mapDomain e)
          (borelLoopToRational (ComplexPoint W[X.over,I])
          (masterFourierLoopTerm (b term.1) c term.2)))
        (fun i => if i ≤ (term.2 : ℤ) then
          monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) v •
            (c • genusZeroFundamentalSolution B (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1) (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor (b term.1)
              (decide (degree term.1 % 2 = 1)) e1 v (((term.2 : ℤ) - i).toNat))
          else 0) := by
  intro F A H J D b degree hb e degI w p hhom hfin hbulk B cor hB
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
  have hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2 := fun a => rfl
  intro e1 u v hv term c
  have hbulkT : ∀ j, ((Polynomial.X : Polynomial ℂ) ^ (e.symm (e j)).2) • b (e.symm (e j)).1 =
      ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) • b (ofLex j).1 := by
    intro j
    rw [Equiv.symm_apply_apply]
    rfl
  have hoddT : ∀ j, decide (degI (e j) % 2 = 1) = decide (degree (ofLex j).1 % 2 = 1) := by
    intro j
    rw [hdegI (e j), Equiv.symm_apply_apply]
    congr 2
    show (degree j.1 + 2 * j.2) % 2 = degree j.1 % 2
    omega
  have hsm : ∀ (pp : Polynomial ℂ) (x : BorelCohomologyRing F ℂ),
      pp • x = Polynomial.aeval (borelLambda F ℂ) pp * x := by
    intro pp x
    rfl
  rw [masterFourierLoopTerm_eq]
  exact fundamentalSolutionTerm_expansion (F := F) hsm
    (equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
      (masterTarget_action_coordinates g) degI
      (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk e1 (v.mapDomain e))
    B cor (fun dd k pp x xs => (geometricBorelCorrelator_slot_linear (masterEquivariantTarget X I) B cor hB).2 dd k [] pp x xs)
    e (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
      (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1)
    (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1))
    (fun a => decide (degI a % 2 = 1)) hbulkT hoddT e1 v hv
    (fun a n ha => ((equivariantFundamentalSolutionCoefficientSpec_def (masterEquivariantTarget X I)
      degI (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) e1 (v.mapDomain e)
      (equivariantFundamentalSolutionCoefficient (masterEquivariantTarget X I)
        (masterTarget_action_coordinates g) degI
        (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk e1 (v.mapDomain e))).mp
      (equivariantFundamentalSolutionCoefficient_atInfinity (masterEquivariantTarget X I)
        (masterTarget_action_coordinates g) degI
        (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk e1 (v.mapDomain e))).2
      B cor hB a n ha)
    (b term.1) (degree term.1) (hb term.1) c term.2

end HodgeAtoms
