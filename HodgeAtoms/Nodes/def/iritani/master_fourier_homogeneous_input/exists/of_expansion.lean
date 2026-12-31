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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.slice_coeff
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniGiventalShift.api
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient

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

/-- Prescribed expansions at infinity are realized by a family of rational Givental series: at
the indices attached to a bulk monomial by the signed slices of a bulk series having the
prescribed expansions, and at the other indices, where zero has the prescribed expansion, by
zero. -/
theorem exists_rationalSlices_of_expansion
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (hω : (masterBlowup_left X.over I ▸ ωY) = ω) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper (W[X.over,I]).hom := inferInstance
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
      Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
        (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
        (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    ∀ (degI : {a : ℕ // 0 < a} → ℕ)
      (G : (gradedNovikovBulkCompletion ℂ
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
      {M : Type} (P : M → Prop) (mbOf : ∀ m, P m → BulkMonomialIndex degI) (ε : M → ℤ)
      (c : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap → M → ℤ →
        BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      (∀ m, ε m * ε m = 1) →
      (∀ (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (m : M)
        (hm : P m), BorelLoopExpansionAtInfinity F ℂ
              (gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology F ℂ)
          (⟨localizedBorelLoopDegree F ℂ,
            localizedBorelLoopDegree_isInternal F ℂ⟩ :
            TauCeti.InternalGrading ℂ
              (LocalizedBorelLoopCohomology F ℂ) ℤ)
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degI d (mbOf m hm) G)
          (fun i => ε m • c d m i)) →
      (∀ d m, ¬ P m → BorelLoopExpansionAtInfinity F ℂ
        (0 : LocalizedBorelLoopCohomology F ℂ) (c d m)) →
      ∃ R : M → localizedRationalGiventalSpace X.over I r hr codimension g ω, ∀ d m,
        BorelLoopExpansionAtInfinity F ℂ
          ((localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
            ⟨(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
                (masterBlowupCurveEquiv X.over I d.val),
              ⟨masterBlowupCurveEquiv X.over I d.val,
                masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩) (c d m) := by
  subst hω
  refine fun degI G M P mbOf ε c hε hP hN => ?_
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  classical
  obtain ⟨Rf, hRpos, hRneg⟩ : ∃ Rf : M →
      localizedRationalGiventalSpace X.over I r hr codimension g (masterBlowup_left X.over I ▸ ωY),
      (∀ m (hm : P m), Rf m =
        ε m • masterRationalBulkSlice X I r hr codimension g ωY degI G (mbOf m hm)) ∧
      ∀ m, ¬ P m → Rf m = 0 :=
    ⟨fun m => if hm : P m then
      ε m • masterRationalBulkSlice X I r hr codimension g ωY degI G (mbOf m hm) else 0,
      fun m hm => dif_pos hm, fun m hm => dif_neg hm⟩
  refine ⟨Rf, fun d m => ?_⟩
  by_cases hm : P m
  · have h := borelLoopExpansionAtInfinity_zsmul (ComplexPoint W[X.over,I]) ℂ (ε m) (hP d m hm)
    have hc : (fun i => ε m • ε m • c d m i) = c d m := by
      funext i
      rw [smul_smul, hε, one_smul]
    have hs := congrArg (fun v => ε m • v)
      (masterSliceCoeff_at_effective X I r hr codimension g ωY degI G d (mbOf m hm))
    have hz := congrArg (fun s => TauCeti.NovikovSeries.coeff s
        ⟨(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
            (masterBlowupCurveEquiv X.over I d.val),
          ⟨masterBlowupCurveEquiv X.over I d.val,
            masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩)
      ((congrArg (localizedRationalGiventalToSeries X.over I r hr codimension g
        (masterBlowup_left X.over I ▸ ωY)) (hRpos m hm)).trans
        (map_zsmul (localizedRationalGiventalToSeries X.over I r hr codimension g
          (masterBlowup_left X.over I ▸ ωY)) (ε m)
          (masterRationalBulkSlice X I r hr codimension g ωY degI G (mbOf m hm))))
    refine (congrArg₂ (fun v u => BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ v u)
      (hz.trans hs) hc.symm).mpr h
  · have hz := (congrArg (localizedRationalGiventalToSeries X.over I r hr codimension g
        (masterBlowup_left X.over I ▸ ωY)) (hRneg m hm)).trans
        (map_zero (localizedRationalGiventalToSeries X.over I r hr codimension g
          (masterBlowup_left X.over I ▸ ωY)))
    refine (congrArg (fun s => BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ
      (TauCeti.NovikovSeries.coeff s
        ⟨(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
            (masterBlowupCurveEquiv X.over I d.val),
          ⟨masterBlowupCurveEquiv X.over I d.val,
            masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩) (c d m)) hz).mpr
      (hN d m hm)

end HodgeAtoms
