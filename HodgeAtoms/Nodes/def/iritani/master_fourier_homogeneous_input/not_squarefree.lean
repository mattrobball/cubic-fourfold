module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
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
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api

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

/-- A rational dressed input vanishes at every bulk monomial in which an odd direction occurs more
than once. -/
theorem masterFourierHomogeneousInput_eq_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      ∀ (w : ℤ) (p : pos) (R : rat), input w p R → ∀ m : M,
        (¬ ∀ j : J, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1) → R m = 0 := by
  intro F A H J M D lat wt L x y pos rat word b degree hb θ input w p R hR m hm
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  letI : IsProjective W[X.over,I].hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper W[X.over,I].hom := inferInstance
  have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hR
  obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ := masterFourierDressedSeries_exists X I g N b degree p _ hdR
  have hzero (d : D) : (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩ = 0 := by
    refine borelLoopExpansionAtInfinity_eq_of_same F ℂ (hexp₁ d m) ?_
    refine Eq.mp (congrArg (BorelLoopExpansionAtInfinity F ℂ 0) (funext fun i => ?_))
      (borelLoopExpansionAtInfinity_zero F ℂ)
    exact (@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
      (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
      (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
      (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
      (fun a => decide (degree a % 2 = 1)) p d m i hm).symm
  refine localizedRationalGiventalToSeries_injective (X := X.over) (I := I) (r := r) (hr := hr)
    (hcodim := codimension) (g := g) (ω := ω) ?_
  rw [map_zero]
  refine TauCeti.NovikovSeries.ext fun ℓ => ?_
  obtain ⟨d, hd⟩ : ∃ d : D, (⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩ : lat.2.1.1) = ℓ := by
    have hcoord := equivariantCurveLattice_coordinates (K := ℂ) ℂ X.over I r hr codimension _ g
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hℓ : ℓ.val ∈ (effectiveNumericalCurveClasses ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)).map lat.1.2.1 :=
      hcoord.2 ▸ ℓ.property
    obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hℓ
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, Subtype.ext ?_⟩
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I
      ((masterBlowupCurveEquiv X.over I).symm δ)) = ℓ.val
    rw [AddEquiv.apply_symm_apply]
    exact hδeq
  rw [← hd]
  exact hzero d

/-- The shifted Fourier word of a series vanishes where the series vanishes. -/
theorem masterShiftedFourierWord_eq_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) {M : Type}
    (offset : masterOrdinaryCoordinateSubgroup N₁[X.over]) (k : ℤ)
    (series : M → localizedRationalGiventalSpace X.over I r hr codimension g ω)
    (l : masterOrdinaryCoordinateSubgroup N₁[X.over]) (m : M) (hm : series m = 0) :
    masterShiftedFourierWord X I r hr codimension g ω offset k series l m = 0 := by
  obtain ⟨h, hval, hser⟩ := iritaniGiventalShift_val_pure X.over I r hr codimension g ω k (series m)
  have hh : h = 0 := by
    refine localizedRationalGiventalToSeries_injective (X := X.over) (I := I) (r := r) (hr := hr)
      (hcodim := codimension) (g := g) (ω := ω) ?_
    have h0 := iritaniNormalizedShiftSeries_zsmul X.over I r hr codimension g ω
      ((masterCurveCoordinates X.over I r hr codimension g).symm
        (MasterCurveCoordinate.mk 0 0 0 k)) 0 0
    rw [zero_smul] at h0
    rw [hser, hm]
    exact (h0.trans (zero_zsmul _)).trans (map_zero _).symm
  refine (masterShiftedFourierWord_apply X I r hr codimension g ω offset k series l m).trans ?_
  rw [hval, hh, TauCeti.NovikovSeries.coeff_single_mul, one_mul, map_zero]
  rfl

end HodgeAtoms
