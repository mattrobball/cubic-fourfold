module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.monomial
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api

public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.injective

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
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

/-- The coefficient of a rational bulk slice at an effective ordinary coordinate is the
coefficient of the bulk series. -/
theorem masterSliceCoeff_at_effective
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper (W[X.over,I]).hom := inferInstance
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    ∀ (ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
      (degI : {a : ℕ // 0 < a} → ℕ)
      (f : (gradedNovikovBulkCompletion ℂ
        (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
        (⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
          localizedBorelLoopDegree_isInternal _ _⟩ :
          TauCeti.InternalGrading ℂ
            (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ℤ)
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degI))
      (q : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
      (mb : BulkMonomialIndex degI),
      (localizedRationalGiventalToSeries X.over I r hr codimension g
        (masterBlowup_left X.over I ▸ ωY)
        (masterRationalBulkSlice X I r hr codimension g ωY degI f mb)).coeff
        ⟨(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
            (masterBlowupCurveEquiv X.over I q.val),
          ⟨masterBlowupCurveEquiv X.over I q.val,
            masterBlowupCurveEquiv_mem_effective X.over I q.property, rfl⟩⟩ =
        gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
          (⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
            localizedBorelLoopDegree_isInternal _ _⟩ :
            TauCeti.InternalGrading ℂ
              (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ℤ)
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degI q mb f := by
  refine fun ωY degI f q mb => ?_
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  have hval : (masterEffectiveOrdinaryCoordinate X I r hr codimension g q).val =
      lat.1.2.1 (masterBlowupCurveEquiv X.over I q.val) :=
    masterEffectiveOrdinaryCoordinate_val X I r hr codimension g q
  have hmem : (masterEffectiveOrdinaryCoordinate X I r hr codimension g q).val ∈
      lat.2.1.1 := by
    rw [hval]
    exact ⟨masterBlowupCurveEquiv X.over I q.val,
      masterBlowupCurveEquiv_mem_effective X.over I q.property, rfl⟩
  have hamb := intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g
    (masterBlowup_left X.over I ▸ ωY)
    (masterRationalBulkSlice X I r hr codimension g ωY degI f mb)
    (masterEffectiveOrdinaryCoordinate X I r hr codimension g q)
  have hmem' : (masterEffectiveOrdinaryCoordinate X I r hr codimension g q).val ∈
      (equivariantCurveLattice ℂ X.over I r hr codimension
        ⟨T, projectiveLineChartAction⟩ g).2.1.1 := hmem
  simp only [dif_pos hmem'] at hamb
  have hsub : (⟨(masterEffectiveOrdinaryCoordinate X I r hr codimension g q).val, hmem'⟩ :
      (equivariantCurveLattice ℂ X.over I r hr codimension
        ⟨T, projectiveLineChartAction⟩ g).2.1.1) =
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I q.val),
        ⟨masterBlowupCurveEquiv X.over I q.val,
          masterBlowupCurveEquiv_mem_effective X.over I q.property, rfl⟩⟩ :=
    Subtype.ext hval
  rw [hsub] at hamb
  rw [← hamb]
  exact masterRationalBulkSlice_coeff X I r hr codimension g ωY degI f mb q

end HodgeAtoms
