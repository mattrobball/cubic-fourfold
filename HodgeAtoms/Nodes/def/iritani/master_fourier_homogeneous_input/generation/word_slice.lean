module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift.api

import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.words.slice_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.words
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.geometric_borel_fs_inputs_exist
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration.nontrivial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.curve_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.not_squarefree
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.conjugated_degree
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.zero
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map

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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "Dt[" X ", " I "]" =>
  effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap
local notation "Lt[" X ", " I "]" =>
  LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ
local notation "Gt[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
    localizedBorelLoopDegree_isInternal (ComplexPoint (masterEquivariantTarget X I).over) ℂ⟩ :
    TauCeti.InternalGrading ℂ Lt[X, I] ℤ)
local notation "Et[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (Dt[X, I]).subtype
local notation "Ct[" X ", " I ", " ω ", " d "]" =>
  gradedNovikovBulkCompletion ℂ Lt[X, I] Gt[X, I] Dt[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Et[X, I, ω] d
local notation "ct[" X ", " I ", " ω ", " d "]" =>
  gradedNovikovBulkCoeff ℂ Lt[X, I] Gt[X, I] Dt[X, I]
    (novikovCurveDegree (masterEquivariantTarget X I)) Et[X, I, ω] d

/-- The shifted words of an input at odd-squarefree monomials are, up to a sign, the coefficients of
the rational slices of the shifted solution of one element, whose coefficients are the family of
loops of the input; at the other monomials the rational representative is zero. -/
theorem exists_masterFourierWord_slice (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let M := J →₀ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
    let x : L := ⟨(0, ![1,0,0]), rfl⟩
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : L → ℤ → rat → L → M → LocalizedBorelLoopCohomology F ℂ :=
      @masterShiftedFourierWord X I _ _ r hr codimension g ω M
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
        (masterEquivariantTarget X I).over := masterTargetModObj g
    let ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme :=
      show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
        (show AmpleRealDivisorClass (W[X.over,I]).left from
          (masterBlowup_left X.over I).symm ▸ ω)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (hbulk : ∀ a q, q ≠ degI a →
          (((Polynomial.X : A) ^ (e.symm a).2) • b (e.symm a).1) q = 0)
        (w : ℤ) (p : pos) (R : rat), input w p R →
        ∃ V : Ct[X, I, ωY, degI],
          (∀ q mb, ct[X, I, ωY, degI] q mb V = borelLoopToRational
            (ComplexPoint (masterEquivariantTarget X I).over)
              (masterFourierHatFamily X I r hr codimension g N b e degI p q mb)) ∧
          (∀ (k : ℤ), k = 0 ∨ k = 1 ∨ k = -1 → ∀ (l : L) (m : M)
            (hm : monomialOddSquarefree e degI m),
            word (if k = -1 then x else 0) k R l m =
              monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
              (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g
                (masterBlowup_left X.over I ▸ ωY)
                (masterRationalBulkSlice X I r hr codimension g ωY degI
                  (masterRationalBulkShift X I r hr codimension g ωY degI k
                    ((equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
              (masterTarget_action_coordinates g) ωY degI
              (fun a => ((Polynomial.X : A) ^ (e.symm a).2) • b (e.symm a).1) hbulk) V))
                  (monomialEquiv e degI ⟨m, hm⟩))).coeff l) ∧
          ∀ m : M, ¬ monomialOddSquarefree e degI m → R m = 0 := by
  intro F A H J M D lat L wt x y pos rat word ωY b degree hb θ input e degI hbulk w p R hR
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  haveI : Nonempty F :=
    (inferInstance : Nonempty (ComplexPoint (masterEquivariantTarget X I).over))
  haveI : Nontrivial H := borelCohomologyRing_nontrivial F
  have hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2 := fun a => rfl
  have hwt : ∀ d : D, wt d = novikovCurveDegree (masterEquivariantTarget X I) d := fun d =>
    masterCurveCoordinate_degree_eq X I r hr codimension g d
  have hp : FourierPositiveInputWeight wt θ degree w p :=
    masterFourierHomogeneousInput_fpw X I r hr codimension g ω N b degree w p R hR
  have hhom := masterFourierHatFamily_homogeneous X I r hr codimension g N b degree hb e degI
    hdegI w p hp hwt
  have hfin := masterFourierHatFamily_finite X I r hr codimension g ω N b e degI p
  refine ⟨rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
    Dt[X, I] (novikovCurveDegree (masterEquivariantTarget X I)) Et[X, I, ωY] degI
    (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin), fun q mb => ?_,
    fun k hk l m hm => masterFourierWord_eq_slice_shift X I r hr codimension g ω N b degree hb e
      hbulk w p R hp hR hhom hfin k hk l m hm, fun m hm => ?_⟩
  · rw [rationalBulkLatticeInclusion_eq_map]
    refine (gradedNovikovBulkMap_coeff _ _ _ _ _ _ _ _ _ q mb).trans
      (congrArg (borelLoopToRational _) ?_)
    exact masterFourierHat_coeff X I r hr codimension g ω N b e degI p w hhom hfin q mb
  · refine masterFourierHomogeneousInput_eq_zero X I r hr codimension g ω N b degree hb w p R hR m
      fun hall => hm ((monomialOddSquarefree_iff e degI m).mpr fun j hjodd => hall j ?_)
    have hpar : degI (e j) % 2 = 1 := Nat.odd_iff.mp hjodd
    rw [hdegI (e j), Equiv.symm_apply_apply] at hpar
    have hgoal : degree j.1 % 2 = 1 := by omega
    exact decide_eq_true hgoal

end HodgeAtoms
