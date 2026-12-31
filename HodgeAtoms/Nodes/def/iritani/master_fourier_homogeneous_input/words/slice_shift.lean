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
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.keylemma
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.slice_coeff
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.monomial_weight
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

/-- The curve coordinates of the effective curve classes of the master space exhaust the
effective coordinates of its curve lattice. -/
private theorem masterFourierWord_coordinate_surjective
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper (W[X.over,I]).hom := inferInstance
    ∀ ℓ : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
      ∃ d : effectiveNumericalCurveClasses (W[X.over,I]).hom,
        (⟨(equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
            (masterBlowupCurveEquiv X.over I d.val),
          ⟨masterBlowupCurveEquiv X.over I d.val,
            masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩ :
          (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1) = ℓ := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  refine fun ℓ => ?_
  have hcoord := equivariantCurveLattice_coordinates (K := ℂ) ℂ X.over I r hr codimension
    _ g
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  have hℓ : ℓ.val ∈ (effectiveNumericalCurveClasses
      ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)).map
          (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 :=
    hcoord.2 ▸ ℓ.property
  obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hℓ
  refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
    masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, ?_⟩
  apply Subtype.ext
  show (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
    (masterBlowupCurveEquiv X.over I ((masterBlowupCurveEquiv X.over I).symm δ)) = ℓ.val
  rw [AddEquiv.apply_symm_apply]
  exact hδeq

/-- The coordinate shift of the word and the coordinate shift of the operator cancel. -/
private theorem masterFourierWord_index (X : SmoothProjectiveComplexVariety) (k : ℤ)
    (hk : k = 0 ∨ k = 1 ∨ k = -1) (l : masterOrdinaryCoordinateSubgroup N₁[X.over]) :
    (-⟨(0, ![min 0 k, 0, 0]), rfl⟩ +
      (l - (if k = -1 then (⟨(0, ![1, 0, 0]), rfl⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) else 0)) :
      masterOrdinaryCoordinateSubgroup N₁[X.over]) = l := by
  have h0 : (⟨(0, ![0, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> rfl
  have h1 : (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      -⟨(0, ![1, 0, 0]), rfl⟩ := by
    apply Subtype.ext
    refine Prod.ext (neg_zero (G := N₁[X.over])).symm (funext fun i => ?_)
    fin_cases i <;> rfl
  rcases hk with rfl | rfl | rfl
  · rw [if_neg (by decide)]
    show -(⟨(0, ![0, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) + (l - 0) = l
    rw [h0]; abel
  · rw [if_neg (by decide)]
    show -(⟨(0, ![0, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) + (l - 0) = l
    rw [h0]; abel
  · rw [if_pos rfl]
    show -(⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) +
      (l - ⟨(0, ![1, 0, 0]), rfl⟩) = l
    rw [h1]; abel

/-- The coefficients of a series multiplied by a monomial with coefficient one. -/
private theorem novikovSeries_coeff_of_eq_single_mul {R H : Type*} [AddGroup H] {N : H →+ ℝ}
    [NonAssocSemiring R] (q h : H) (a s : TauCeti.NovikovSeries R H N)
    (hs : s = TauCeti.NovikovSeries.single q 1 * a) : s.coeff h = a.coeff (-q + h) := by
  rw [hs, TauCeti.NovikovSeries.coeff_single_mul, one_mul]

/-- Two localized loops whose expansions differ by a sign, computed with two choices of the
finite sums over decompositions, differ by that sign. -/
private theorem borelLoopExpansion_eq_sign_smul {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {D : Type*} [AddMonoid D]
    (c : Finset.HasAntidiagonal D → ℤ → BorelCohomologyRing Y ℂ)
    (i₁ i₂ : Finset.HasAntidiagonal D) (ε : ℤ) (hε : ε * ε = 1)
    {v u : LocalizedBorelLoopCohomology Y ℂ}
    (hv : BorelLoopExpansionAtInfinity Y ℂ v (c i₁))
    (hu : BorelLoopExpansionAtInfinity Y ℂ u (fun i => ε • c i₂ i)) : v = ε • u := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  refine borelLoopExpansionAtInfinity_eq_of_same Y ℂ hv ?_
  have h := borelLoopExpansionAtInfinity_zsmul Y ℂ ε hu
  have hc : (fun i => ε • ε • c i₁ i) = c i₁ := by
    funext i
    rw [smul_smul, hε, one_smul]
  exact hc ▸ h

/-- The ambient image of the normalized shift is the ambient image of the slice of the shifted
bulk series. -/
private theorem masterFourierWord_hamb_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper (W[X.over,I]).hom := inferInstance
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    ∀ (ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
      (degI : {a : ℕ // 0 < a} → ℕ) (k : ℤ)
      (G : gradedNovikovBulkCompletion ℂ
        (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
        (⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
          localizedBorelLoopDegree_isInternal _ _⟩ :
          TauCeti.InternalGrading ℂ
            (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ℤ)
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ωY).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degI)
      (mb : BulkMonomialIndex degI)
      (hS : localizedRationalGiventalSpace X.over I r hr codimension g (masterBlowup_left X.over I ▸ ωY))
      (hhSval : ∀ h : masterOrdinaryCoordinateSubgroup N₁[X.over],
        (iritaniGiventalShift X.over I r hr codimension g (masterBlowup_left X.over I ▸ ωY)
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            (MasterCurveCoordinate.mk 0 0 0 k))
          (masterRationalBulkSlice X I r hr codimension g ωY degI G mb)).val.coeff h =
        (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g
          (masterBlowup_left X.over I ▸ ωY) hS).coeff
          (-(⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) + h)),
      intoAmbientLocalizedGiventalSpace X.over I r hr codimension g (masterBlowup_left X.over I ▸ ωY) hS =
        intoAmbientLocalizedGiventalSpace X.over I r hr codimension g (masterBlowup_left X.over I ▸ ωY)
          (masterRationalBulkSlice X I r hr codimension g ωY degI
            (masterRationalBulkShift X I r hr codimension g ωY degI k G) mb) := by
  intro F ωY degI k G mb hS hhSval
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper (W[X.over,I]).hom := inferInstance
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  apply TauCeti.NovikovSeries.ext
  intro c
  by_cases hc : c.val ∈ lat.2.1.1
  · obtain ⟨d, hd⟩ := masterFourierWord_coordinate_surjective X I r hr codimension g ⟨c.val, hc⟩
    have hcord : masterEffectiveOrdinaryCoordinate X I r hr codimension g d = c := by
      apply Subtype.ext
      exact (masterEffectiveOrdinaryCoordinate_val X I r hr codimension g d).trans
        (congrArg Subtype.val hd)
    have hspec0 := masterRationalBulkShift_coeff X I r hr codimension g ωY degI
    rw [← hcord,
      masterRationalBulkSlice_coeff X I r hr codimension g ωY degI
        (masterRationalBulkShift X I r hr codimension g ωY degI k G) mb d]
    have hspec := hspec0 k G d mb
    refine Eq.trans ?_ (hspec.trans (hhSval _)).symm
    rw [add_comm (masterEffectiveOrdinaryCoordinate X I r hr codimension g d),
      neg_add_cancel_left]
  · rw [intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g (masterBlowup_left X.over I ▸ ωY) hS c,
      intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g
        (masterBlowup_left X.over I ▸ ωY)
        (masterRationalBulkSlice X I r hr codimension g ωY degI
          (masterRationalBulkShift X I r hr codimension g ωY degI k G) mb) c,
      dif_neg hc, dif_neg hc]

/-- The rational input at an odd-squarefree monomial is the monomial sign times the slice of
any bulk series whose coefficients have the expansions of the fundamental solution. -/
private theorem masterFourierWord_input_eq_slice
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (N : ℕ)
    (ωY : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) :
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
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ)
          (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)) (degree : Fin N → ℕ)
      (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p : effectiveNumericalCurveClasses (W[X.over,I]).hom →
          ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ))
        (R : ((Fin N ×ₗ ℕ) →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g
          (masterBlowup_left X.over I ▸ ωY)),
        MasterFourierHomogeneousInput X I r hr codimension g (masterBlowup_left X.over I ▸ ωY) N b degree w p R →
        ∀ (G : (gradedNovikovBulkCompletion ℂ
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
          (m : (Fin N ×ₗ ℕ) →₀ ℕ) (hm : monomialOddSquarefree e degI m),
        (∀ (B : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ ≃ₗ[Polynomial ℂ]
              Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
            (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
              ℕ → List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) →
              Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)),
          GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
          letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωY
          ∀ d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap,
            BorelLoopExpansionAtInfinity F ℂ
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
          degI d (monomialEquiv e degI ⟨m, hm⟩) G)
              (fun i => monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
                fundamentalSolutionTangentCoefficient B
                  (fun a : Fin N ×ₗ ℕ =>
                    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
                  (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
                  (fun a => decide (degree a % 2 = 1)) p d m i)) →
        R m = monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
          masterRationalBulkSlice X I r hr codimension g ωY degI G
            (monomialEquiv e degI ⟨m, hm⟩) := by
  refine fun b degree e w p R hR G m hm hkey => ?_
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
  apply localizedRationalGiventalToSeries_injective (X := X.over) (I := I) (r := r) (hr := hr)
    (hcodim := codimension) (g := g) (ω := (masterBlowup_left X.over I ▸ ωY))
  apply TauCeti.NovikovSeries.ext
  intro ℓ
  obtain ⟨d, rfl⟩ := masterFourierWord_coordinate_surjective X I r hr codimension g ℓ
  have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g
    (masterBlowup_left X.over I ▸ ωY) N b degree w p R hR
  obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ :=
    masterFourierDressedSeries_exists X I g N b degree p _ hdR
  have hmain := borelLoopExpansion_eq_sign_smul
    (fun inst => @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _ inst _ B₁
      (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
      (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
      (fun a => decide (degree a % 2 = 1)) p d m)
    (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁)
    (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωY)
    (monomialEpsilonSign e
      (fun a => decide ((degree (e.symm a).1 + 2 * (e.symm a).2) % 2 = 1)) m)
    (monomialEpsilonSign_mul_self e _ m)
    (hexp₁ d m) (hkey B₁ cor₁ h₁ d)
  refine hmain.trans ?_
  rw [map_zsmul]
  exact congrArg (fun v => monomialEpsilonSign e
      (fun a => decide ((degree (e.symm a).1 + 2 * (e.symm a).2) % 2 = 1)) m • v)
    (masterSliceCoeff_at_effective X I r hr codimension g ωY _ G d _).symm

/-- The shifted word of a rational input is the monomial sign times the coefficient of the
slice of the shifted bulk series, for any bulk series whose coefficients have the expansions of
the fundamental solution. -/
theorem masterFourierWord_eq_slice_shift_of_expansion
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ)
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
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ)
          (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)) (degree : Fin N → ℕ)
      (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}),
      let degI (a : {a : ℕ // 0 < a}) : ℕ := degree (e.symm a).1 + 2 * (e.symm a).2
      ∀ (w : ℤ) (p : effectiveNumericalCurveClasses (W[X.over,I]).hom →
          ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ))
        (R : ((Fin N ×ₗ ℕ) →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g
          ω),
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
        ∀ (G : (gradedNovikovBulkCompletion ℂ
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
          (m : (Fin N ×ₗ ℕ) →₀ ℕ) (hm : monomialOddSquarefree e degI m),
        (∀ (B : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ ≃ₗ[Polynomial ℂ]
              Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
            (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
              ℕ → List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) →
              Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)),
          GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
          letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωY
          ∀ d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap,
            BorelLoopExpansionAtInfinity F ℂ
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
          degI d (monomialEquiv e degI ⟨m, hm⟩) G)
              (fun i => monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
                fundamentalSolutionTangentCoefficient B
                  (fun a : Fin N ×ₗ ℕ =>
                    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
                  (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
                  (fun a => decide (degree a % 2 = 1)) p d m i)) →
        ∀ (k : ℤ), k = 0 ∨ k = 1 ∨ k = -1 →
          ∀ l : masterOrdinaryCoordinateSubgroup N₁[X.over],
          masterShiftedFourierWord X I r hr codimension g ω
              (if k = -1 then (⟨(0, ![1, 0, 0]), rfl⟩ :
                masterOrdinaryCoordinateSubgroup N₁[X.over]) else 0) k R l m =
            monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
              (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g
                (masterBlowup_left X.over I ▸ ωY)
                (masterRationalBulkSlice X I r hr codimension g ωY degI
                  (masterRationalBulkShift X I r hr codimension g ωY degI k G)
                  (monomialEquiv e degI ⟨m, hm⟩))).coeff l := by
  subst hω
  refine fun b degree e w p R hR G m hm hkey k hk l => ?_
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
  have hRm := masterFourierWord_input_eq_slice X I r hr codimension g N ωY b degree e w p R
    hR G m hm hkey
  obtain ⟨hS, hhSval, hhSser⟩ := iritaniGiventalShift_val_pure X.over I r hr codimension g
    (masterBlowup_left X.over I ▸ ωY) k
    (masterRationalBulkSlice X I r hr codimension g ωY _ G (monomialEquiv e _ ⟨m, hm⟩))
  obtain ⟨hR2, hhRval, hhRser⟩ := iritaniGiventalShift_val_pure X.over I r hr codimension g
    (masterBlowup_left X.over I ▸ ωY) k (R m)
  have hhR : hR2 = monomialEpsilonSign e
      (fun a => decide ((degree (e.symm a).1 + 2 * (e.symm a).2) % 2 = 1)) m • hS := by
    apply localizedRationalGiventalToSeries_injective (X := X.over) (I := I) (r := r) (hr := hr)
      (hcodim := codimension) (g := g) (ω := (masterBlowup_left X.over I ▸ ωY))
    rw [hhRser, hRm, iritaniNormalizedShiftSeries_zsmul, ← hhSser, map_zsmul]
  have hamb := masterFourierWord_hamb_eq X I r hr codimension g ωY _ k G
    (monomialEquiv e _ ⟨m, hm⟩) hS
    (fun h => novikovSeries_coeff_of_eq_single_mul _ h _ _ hhSval)
  rw [masterShiftedFourierWord_apply]
  refine (novikovSeries_coeff_of_eq_single_mul _ _ _ _ hhRval).trans ?_
  rw [masterFourierWord_index X k hk l, hhR, map_zsmul, hamb]
  first
    | rfl
    | exact TauCeti.NovikovSeries.coeff_smul _ _ _
    | simp only [TauCeti.NovikovSeries.coeff_smul]

end HodgeAtoms
