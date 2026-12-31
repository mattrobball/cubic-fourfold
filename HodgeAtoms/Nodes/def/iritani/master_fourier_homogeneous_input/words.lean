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

/-- Transport along an equality of schemes and back along its symmetric
equality returns the original ample class. -/
private theorem castAmpleClass_eq_of_symm_cast {α β : Scheme} (h : α = β)
    (ωY : AmpleRealDivisorClass α) (ω : AmpleRealDivisorClass β)
    (hωY : ωY = (h.symm ▸ ω)) : (h ▸ ωY) = ω := by
  cases h
  exact hωY

/-- Word equation through the bridge: for `k = 0, 1, -1`, the shifted word of
a dressed input at an ordinary coordinate and odd-squarefree monomial is the
epsilon sign times the coefficient of the corresponding slice of the shifted
hat element. -/
@[blueprint "master_fourier_word_eq_slice_shift"]
theorem masterFourierWord_eq_slice_shift (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
        (w : ℤ) (p : pos) (R : rat),
        FourierPositiveInputWeight wt θ degree w p → input w p R →
        ∀ (hhom : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)),
        ∀ (hfin : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite),
        ∀ (k : ℤ), k = 0 ∨ k = 1 ∨ k = -1 → ∀ (l : L) (m : M),
          (hm : monomialOddSquarefree e degI m) →
          word (if k = -1 then x else 0) k R l m =
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
            (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g
              (masterBlowup_left X.over I ▸ ωY)
              (masterRationalBulkSlice X I r hr codimension g ωY degI
                (masterRationalBulkShift X I r hr codimension g ωY degI k
                  ((equivariantFundamentalSolutionEquiv (masterEquivariantTarget X I)
                    (masterTarget_action_coordinates g) ωY degI
                    (fun a => ((Polynomial.X : A) ^ (e.symm a).2) • b (e.symm a).1) hbulk)
                  (rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over)
                    (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
                    (novikovCurveDegree (masterEquivariantTarget X I))
                    ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
                      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
                    degI
                    (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin))))
                (monomialEquiv e degI ⟨m, hm⟩))).coeff l := by
  refine fun b degree hb e hbulk w p R _ hR hhom hfin k hk l m hm => ?_
  exact masterFourierWord_eq_slice_shift_of_expansion X I r hr codimension g ω N
    (show AmpleRealDivisorClass (masterEquivariantTarget X I).scheme from
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω))
    (castAmpleClass_eq_of_symm_cast (masterBlowup_left X.over I) _ ω rfl)
    b degree e w p R hR _ m hm
    (fun B cor h d => masterFourierHat_coeff_expansion X I r hr codimension g ω N b degree hb e
      w p hhom hfin hbulk B cor h d m hm) k hk l

/-- Equality of inputs through the bridge: two dressed inputs with the same
hat element have the same positive input. -/
@[blueprint "master_fourier_input_fst_of_hat_eq"]
theorem masterFourierInput_fst_of_hat_eq (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p p' : pos) (R R' : rat),
        FourierPositiveInputWeight wt θ degree w p →
        FourierPositiveInputWeight wt θ degree w p' →
        input w p R → input w p' R' →
        ∀ (hhom : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)),
        ∀ (hfin : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite),
        ∀ (hhom' : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p' q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)),
        ∀ (hfin' : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p' t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite),
        masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin =
          masterFourierHat X I r hr codimension g ω N b e degI p' w hhom' hfin' →
        p = p' := by
  intro F A H J M D lat wt L x y pos rat word b degree hb θ input e degI w p p' R R'
    hp hp' hR hR' hhom hfin hhom' hfin' hhat
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  funext d m
  by_cases hm : monomialOddSquarefree e degI m
  · have hcoeff : masterFourierHatFamily X I r hr codimension g N b e degI p d
        (monomialEquiv e degI ⟨m, hm⟩) =
        masterFourierHatFamily X I r hr codimension g N b e degI p' d
        (monomialEquiv e degI ⟨m, hm⟩) := by
      rw [← masterFourierHat_coeff X I r hr codimension g ω N b e degI p w hhom hfin d
            (monomialEquiv e degI ⟨m, hm⟩),
          ← masterFourierHat_coeff X I r hr codimension g ω N b e degI p' w hhom' hfin' d
            (monomialEquiv e degI ⟨m, hm⟩), hhat]
    have hfam : ∀ (r' : pos), masterFourierHatFamily X I r hr codimension g N b e degI r' d
          (monomialEquiv e degI ⟨m, hm⟩) =
        monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
          masterFourierLoopOfInput X I r hr codimension g N b r' d m := by
      intro r'
      rw [masterFourierHatFamily_eq X I r hr codimension g N b e degI r' d
        (monomialEquiv e degI ⟨m, hm⟩), Equiv.symm_apply_apply]
    rw [hfam p, hfam p'] at hcoeff
    have hε : (monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m) *
        (monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m) = 1 := by
      rw [monomialEpsilonSign_eq, ← mul_pow]
      simp
    have hloop : masterFourierLoopOfInput X I r hr codimension g N b p d m =
        masterFourierLoopOfInput X I r hr codimension g N b p' d m := by
      have hcc := congrArg
        (fun y => (monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m) • y) hcoeff
      rwa [smul_smul, smul_smul, hε, one_smul, one_smul] at hcc
    have hkey : ∀ (r' : pos) (a : Fin N) (z : ℕ),
        (b.repr ((masterFourierLoopOfInput X I r hr codimension g N b r' d m).coeff z)) a =
          r' d m (a, z) := by
      intro r' a z
      rw [masterFourierLoopOfInput_coeff X I r hr codimension g N b r' d m z]
      simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      by_cases hmem : (a, z) ∈ (r' d m).support
      · rw [Finset.sum_eq_single (a, z)]
        · simp [Module.Basis.repr_self]
        · intro term hterm hne
          by_cases h2 : term.2 = z
          · rw [if_pos h2]
            have h1a : term.1 ≠ a := fun h => hne (Prod.ext h h2)
            simp [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
              Finsupp.single_apply, h1a]
          · rw [if_neg h2]
            simp
        · intro hnot
          exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hmem).symm
        · intro term hterm
          by_cases h2 : term.2 = z
          · rw [if_pos h2]
            have h1a : term.1 ≠ a := by
              intro h
              have hte : term = (a, z) := Prod.ext h h2
              rw [hte] at hterm
              exact hmem hterm
            simp [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
              Finsupp.single_apply, h1a]
          · rw [if_neg h2]
            simp
    apply Finsupp.ext
    intro term
    show p d m (term.1, term.2) = p' d m (term.1, term.2)
    rw [← hkey p term.1 term.2, ← hkey p' term.1 term.2, hloop]
  · have hm' : ∃ j, Odd (degI (e j)) ∧ 1 < m j := by
      rw [monomialOddSquarefree_iff] at hm
      push_neg at hm
      obtain ⟨j, hj1, hj2⟩ := hm
      exact ⟨j, hj1, by omega⟩
    obtain ⟨j, hjodd, hjgt⟩ := hm'
    have hθodd : Odd (θ j) := by
      obtain ⟨k, hk⟩ := hjodd
      have hdeg : degI (e j) = degree j.1 + 2 * j.2 := by
        show degree (e.symm (e j)).1 + 2 * (e.symm (e j)).2 = degree j.1 + 2 * j.2
        simp
      show Odd (2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ))
      refine ⟨-(k : ℤ), ?_⟩
      have hk' : ((degI (e j) : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      rw [hdeg] at hk'
      push_cast at hk'
      linarith
    rw [(fourierPositiveInputWeight_iff L θ degree w p).mp hp |>.1 d m ⟨j, hθodd, hjgt⟩,
      (fourierPositiveInputWeight_iff L θ degree w p').mp hp' |>.1 d m ⟨j, hθodd, hjgt⟩]

/-- Equality of inputs through the bridge, coefficient form: two dressed inputs
for the same positive input have the same rational series coefficients at
effective curve classes. -/
@[blueprint "master_fourier_input_coeff_eq"]
theorem masterFourierInput_coeff_eq (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p : pos) (R R' : rat),
        input w p R → input w p R' → ∀ (d : D) (m : M),
        (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
            ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩ =
          (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
            ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩ := by
  intro F A H J M D lat wt L x y pos rat word b degree hb θ input e degI w p R R' hR hR'
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : IsProjective W[X.over,I].hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper W[X.over,I].hom := inferInstance
  have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hR
  have hdR' := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R' hR'
  obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ :=
    masterFourierDressedSeries_exists X I g N b degree p _ hdR
  obtain ⟨ω₂, B₂, cor₂, h₂, hexp₂⟩ :=
    masterFourierDressedSeries_exists X I g N b degree p _ hdR'
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  obtain ⟨hB, hcor⟩ := geometricBorelFundamentalSolutionInputs_unique
    (masterEquivariantTarget X I) (masterTarget_action_coordinates g) B₁ B₂ cor₁ cor₂ h₁ h₂
  intro d m
  have h2 := hexp₂ d m
  have hseq : ∀ i : ℤ,
      @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
          (fun a => decide (degree a % 2 = 1)) p d m i =
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1)) p d m i := by
    intro i
    by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
    · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
            (fun a => decide (degree a % 2 = 1)) p d m i hsq,
          @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1)) p d m i hsq]
      have hanti : @Finset.antidiagonal _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) d =
          @Finset.antidiagonal _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) d := by
        ext u
        exact (@Finset.mem_antidiagonal _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ _).trans
          (@Finset.mem_antidiagonal _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ _).symm
      rw [hanti, ← hB, ← hcor]
    · rw [@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
            (fun a => decide (degree a % 2 = 1)) p d m i hsq,
          @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1)) p d m i hsq]
  have hseqf : @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
        (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
        (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
        (fun a => decide (degree a % 2 = 1)) p d m =
      @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
        (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
        (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
        (fun a => decide (degree a % 2 = 1)) p d m := funext hseq
  have h2' : BorelLoopExpansionAtInfinity F ℂ
      ((localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
        ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
          ⟨masterBlowupCurveEquiv X.over I d.val,
            masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩)
      (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
        (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
        (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
        (fun a => decide (degree a % 2 = 1)) p d m) := hseqf ▸ h2
  exact borelLoopExpansionAtInfinity_eq_of_same F ℂ (hexp₁ d m) h2'

@[blueprint "master_fourier_input_eq_of_hat_eq"]
theorem masterFourierInput_eq_of_hat_eq (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p p' : pos) (R R' : rat),
        FourierPositiveInputWeight wt θ degree w p →
        FourierPositiveInputWeight wt θ degree w p' →
        input w p R → input w p' R' →
        ∀ (hhom : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)),
        ∀ (hfin : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite),
        ∀ (hhom' : ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p' q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)),
        ∀ (hfin' : ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p' t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite),
        masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin =
          masterFourierHat X I r hr codimension g ω N b e degI p' w hhom' hfin' →
        p = p' ∧ R = R' := by
  intro F A H J M D lat wt L x y pos rat word b degree hb θ input e degI w p p' R R'
    hp hp' hR hR' hhom hfin hhom' hfin' hhat
  letI : IsProjective W[X.over,I].hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper W[X.over,I].hom := inferInstance
  have hp_eq := masterFourierInput_fst_of_hat_eq X I r hr codimension g ω N b degree hb e
    w p p' R R' hp hp' hR hR' hhom hfin hhom' hfin' hhat
  rw [← hp_eq] at hR'
  refine ⟨hp_eq, ?_⟩
  funext m
  refine localizedRationalGiventalToSeries_injective (X := X.over) (I := I) (r := r) (hr := hr)
    (hcodim := codimension) (g := g) (ω := ω) ?_
  apply TauCeti.NovikovSeries.ext
  intro ℓ
  have hsurj : ∃ d : D, (⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩ : lat.2.1.1) = ℓ := by
    have hcoord := equivariantCurveLattice_coordinates (K := ℂ) ℂ X.over I r hr codimension
      _ g
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hℓ : ℓ.val ∈ (effectiveNumericalCurveClasses
        ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)).map lat.1.2.1 :=
      hcoord.2 ▸ ℓ.property
    obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hℓ
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, ?_⟩
    apply Subtype.ext
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I
      ((masterBlowupCurveEquiv X.over I).symm δ)) = ℓ.val
    rw [AddEquiv.apply_symm_apply]
    exact hδeq
  obtain ⟨d, hd⟩ := hsurj
  rw [← hd]
  exact masterFourierInput_coeff_eq X I r hr codimension g ω N b degree hb e w p R R'
    hR hR' d m
