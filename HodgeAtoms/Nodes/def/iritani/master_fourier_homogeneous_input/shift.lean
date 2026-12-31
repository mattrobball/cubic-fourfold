module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bridge
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.words
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.geometric_borel_fs_inputs_exist
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.«exists»
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration.nontrivial
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.curve_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.not_squarefree
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.conjugated_degree
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.zero
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api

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

/-- The unit shift of a dressed homogeneous input, and `x` times its inverse shift, are again dressed
homogeneous inputs, of weight two higher. -/
@[blueprint "master_fourier_homogeneous_input_shift"]
theorem masterFourierHomogeneousInput_shift (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      let input : ℤ → pos → rat → Prop :=
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
      ∀ (w : ℤ) (p : pos) (R : rat), input w p R →
        (∃ p' R', input (w+2) p' R' ∧ word 0 1 R = word 0 0 R') ∧
        ∃ p' R', input (w+2) p' R' ∧ word x (-1) R = word 0 0 R' := by
  intro F A H J M D lat L wt x y pos rat word b degree hb θ input w p R hR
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
  obtain ⟨e, hbulk⟩ := exists_bulk_enumeration F N b degree hb
  let degI : {a : ℕ // 0 < a} → ℕ := fun a => degree (e.symm a).1 + 2 * (e.symm a).2
  have hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2 := fun a => rfl
  have hwt : ∀ d : D, wt d = novikovCurveDegree (masterEquivariantTarget X I) d := fun d =>
    masterCurveCoordinate_degree_eq X I r hr codimension g d
  have hp : FourierPositiveInputWeight wt θ degree w p :=
    masterFourierHomogeneousInput_fpw X I r hr codimension g ω N b degree w p R hR
  have hhom := masterFourierHatFamily_homogeneous X I r hr codimension g N b degree hb e degI
    hdegI w p hp hwt
  have hfin := masterFourierHatFamily_finite X I r hr codimension g ω N b e degI p
  let ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme :=
    (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω))
  -- both shifts are treated together
  have main : ∀ k : ℤ, k = 1 ∨ k = -1 → ∃ p' R', input (w + 2) p' R' ∧
      word (if k = -1 then x else 0) k R = word 0 0 R' := by
    intro k hk
    obtain ⟨h, hh, hh'⟩ := exists_homogeneous_conjugated_shift X I r hr codimension g ωY degI
      (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk k hk w
      (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin) (fun q mb => by
        refine Eq.mpr (congrArg (fun v => v ∈ _)
          (masterFourierHat_coeff X I r hr codimension g ω N b e degI p w hhom hfin q mb)) ?_
        exact hhom q mb)
    obtain ⟨p', hp', hfam⟩ := masterFourierHatFamily_surjective X I r hr codimension g N b degree hb
      e degI hdegI (w + 2) h hh hwt
    obtain ⟨R', hR'⟩ := exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hb
      (w + 2) p' hp'
    refine ⟨p', R', hR', ?_⟩
    funext l m
    by_cases hm : monomialOddSquarefree e degI m
    · have hhom' := masterFourierHatFamily_homogeneous X I r hr codimension g N b degree hb e degI
        hdegI (w + 2) p' hp' hwt
      have hfin' := masterFourierHatFamily_finite X I r hr codimension g ω N b e degI p'
      have h1 := masterFourierWord_eq_slice_shift X I r hr codimension g ω N b degree hb e hbulk w p R
        hp hR hhom hfin k (Or.inr hk) l m hm
      have h2 := masterFourierWord_eq_slice_shift X I r hr codimension g ω N b degree hb e hbulk
        (w + 2) p' R' hp' hR' hhom' hfin' 0 (Or.inl rfl) l m hm
      rw [masterRationalBulkShift_zero X I r hr codimension g ωY degI] at h2
      -- the two lattice elements agree after the fundamental solution
      have key : rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degI (masterFourierHat X I r hr codimension g ω N b e degI p' (w + 2) hhom' hfin') =
          (equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
            (masterTarget_action_coordinates g) ωY degI
            (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk).symm
            (masterRationalBulkShift X I r hr codimension g ωY degI k
              ((equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
                (masterTarget_action_coordinates g) ωY degI
                (fun a => ((Polynomial.X : Polynomial ℂ) ^ (e.symm a).2) • b (e.symm a).1) hbulk)
                (rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
                  (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
                  (novikovCurveDegree (masterEquivariantTarget X I))
                  ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
                    (effectiveNumericalCurveClasses
                      (masterEquivariantTarget X I).structureMap).subtype)
                  degI (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin)))) := by
        refine gradedNovikovBulkCoeff_ext _ _ _ _ _ _ _ fun q mb => ?_
        refine Eq.trans ?_ (hh' q mb)
        rw [rationalBulkLatticeInclusion_eq_map]
        refine (gradedNovikovBulkMap_coeff _ _ _ _ _ _ _ _ _ q mb).trans
          (congrArg (borelLoopToRational _) ?_)
        exact (masterFourierHat_coeff X I r hr codimension g ω N b e degI p' (w + 2) hhom' hfin'
          q mb).trans (hfam q mb)
      rw [key, LinearEquiv.apply_symm_apply] at h2
      exact h1.trans h2.symm
    · have hnot : ¬ ∀ j : J, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1 := by
        intro hall
        refine hm ((monomialOddSquarefree_iff e degI m).mpr fun j hjodd => hall j ?_)
        have hpar : degI (e j) % 2 = 1 := Nat.odd_iff.mp hjodd
        rw [hdegI (e j), Equiv.symm_apply_apply] at hpar
        have hgoal : degree j.1 % 2 = 1 := by omega
        exact decide_eq_true hgoal
      exact (masterShiftedFourierWord_eq_zero X I r hr codimension g ω _ k R l m
        (masterFourierHomogeneousInput_eq_zero X I r hr codimension g ω N b degree hb w p R hR m
          hnot)).trans (masterShiftedFourierWord_eq_zero X I r hr codimension g ω _ 0 R' l m
        (masterFourierHomogeneousInput_eq_zero X I r hr codimension g ω N b degree hb (w + 2) p' R'
          hR' m hnot)).symm
  obtain ⟨p₁, R₁, h₁, h₁'⟩ := main 1 (Or.inl rfl)
  obtain ⟨p₂, R₂, h₂, h₂'⟩ := main (-1) (Or.inr rfl)
  rw [if_neg (by decide)] at h₁'
  rw [if_pos rfl] at h₂'
  exact ⟨⟨p₁, R₁, h₁, h₁'⟩, ⟨p₂, R₂, h₂, h₂'⟩⟩

end HodgeAtoms
