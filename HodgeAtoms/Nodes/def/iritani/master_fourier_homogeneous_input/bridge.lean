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

/-- The polynomial loop assembled from one coefficient of a positive input:
the sum over its `(i, z)` terms of `C (c • b i) * X ^ z`. -/
@[blueprint "master_fourier_loop_of_input"]
noncomputable def masterFourierLoopOfInput (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    Module.Basis (Fin N) A H →
      (D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)) → D → (J →₀ ℕ) →
      BorelLoopCohomologyRing F ℂ := by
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
  exact fun b p d m => (p d m).sum fun term c => Polynomial.C (c • b term.1) * Polynomial.X ^ term.2

/-- The polynomial loop assembled from one coefficient of a positive input, in
sum form: the sum over its `(i, z)` terms of `C (c • b i) * X ^ z`. -/
theorem masterFourierLoopOfInput_eq (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    ∀ (b : Module.Basis (Fin N) A H) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ),
      masterFourierLoopOfInput X I r hr codimension g N b p d m =
        (p d m).sum fun term c => Polynomial.C (c • b term.1) * Polynomial.X ^ term.2 := by
  intro F A H J D b p d m
  rfl

/-- The hat coefficient family: at a curve class and bulk monomial index, the
epsilon sign times the loop assembled from the corresponding monomial of `p`. -/
@[blueprint "master_fourier_hat_family"]
noncomputable def masterFourierHatFamily (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    Module.Basis (Fin N) A H → ((Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a}) →
      ∀ (degI : {a : ℕ // 0 < a} → ℕ), (D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)) →
      effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
      BulkMonomialIndex degI → BorelLoopCohomologyRing F ℂ := by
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
  exact fun b e degI p d mb =>
    monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
        ((monomialEquiv e degI).symm mb).val •
      masterFourierLoopOfInput X I r hr codimension g N b p d
        ((monomialEquiv e degI).symm mb).val

/-- The hat coefficient family at a curve class and bulk monomial index, in
epsilon-signed loop form. -/
theorem masterFourierHatFamily_eq (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    ∀ (b : Module.Basis (Fin N) A H) (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
      (degI : {a : ℕ // 0 < a} → ℕ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (d : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
      (mb : BulkMonomialIndex degI),
      masterFourierHatFamily X I r hr codimension g N b e degI p d mb =
        monomialEpsilonSign e (fun a => decide (degI a % 2 = 1))
            (((monomialEquiv e degI).symm mb).val) •
          masterFourierLoopOfInput X I r hr codimension g N b p d
            (((monomialEquiv e degI).symm mb).val) := by
  intro F A H J D b e degI p d mb
  rfl

/-- The hat element of the polynomial graded completion: the unique element
with the hat coefficient family, from the recognition theorem. -/
@[blueprint "master_fourier_hat"]
noncomputable def masterFourierHat (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    ∀ (b : Module.Basis (Fin N) A H) (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
      (degI : {a : ℕ // 0 < a} → ℕ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)) (w : ℤ),
      (∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
        (borelLoopIntegerGrading F).piece
          (w - novikovCurveDegree (masterEquivariantTarget X I) q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1)) →
      (∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite) →
      gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F)
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
          (show AmpleRealDivisorClass (W[X.over,I]).left from
            (masterBlowup_left X.over I).symm ▸ ω)).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degI := by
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
  exact fun b e degI p w hhom hfin =>
    (gradedNovikovBulkCompletion_existsUnique_of_coeff ℂ
      (borelLoopIntegerGrading (ComplexPoint W[X.over,I])) (novikovCurveDegree (masterEquivariantTarget X I))
      ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
        (show AmpleRealDivisorClass (W[X.over,I]).left from
          (masterBlowup_left X.over I).symm ▸ ω)).comp
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
      degI w (masterFourierHatFamily X I r hr codimension g N b e degI p) hhom hfin).exists.choose

/-- The `z`-coefficient of the loop assembled from an input coefficient. -/
theorem masterFourierLoopOfInput_coeff (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    ∀ (b : Module.Basis (Fin N) A H) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (d : D) (m : J →₀ ℕ) (z : ℕ),
      (masterFourierLoopOfInput X I r hr codimension g N b p d m).coeff z =
        (p d m).sum fun term c => if term.2 = z then c • b term.1 else 0 := by
  intro F A H J D b p d m z
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  unfold masterFourierLoopOfInput
  rw [Finsupp.sum, Finsupp.sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun term _ => ?_
  by_cases h : term.2 = z
  · simp [h, Polynomial.coeff_C_mul_X_pow]
  · have hz : ¬z = term.2 := fun hh => h hh.symm
    simp [h, hz, Polynomial.coeff_C_mul_X_pow]

/-- The coefficients of the hat element are the hat coefficient family. -/
theorem masterFourierHat_coeff (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    ∀ (b : Module.Basis (Fin N) A H) (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
      (degI : {a : ℕ // 0 < a} → ℕ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)) (w : ℤ)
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
      (q : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
      (mb : BulkMonomialIndex degI),
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
            (show AmpleRealDivisorClass (W[X.over,I]).left from
              (masterBlowup_left X.over I).symm ▸ ω)).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degI q mb (masterFourierHat X I r hr codimension g ω N b e degI p w hhom hfin) =
        masterFourierHatFamily X I r hr codimension g N b e degI p q mb := by
  intro F A H J D b e degI p w hhom hfin q mb
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  unfold masterFourierHat
  exact (gradedNovikovBulkCompletion_existsUnique_of_coeff ℂ
    (borelLoopIntegerGrading F) (novikovCurveDegree (masterEquivariantTarget X I))
    ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω)).comp
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
    degI w (masterFourierHatFamily X I r hr codimension g N b e degI p)
    hhom hfin).exists.choose_spec q mb

/-- Homogeneity of the hat coefficient family for a positive input whose
curve weight agrees with the Novikov degree of the master target. -/
theorem masterFourierHatFamily_homogeneous (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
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
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
        (degI : {a : ℕ // 0 < a} → ℕ)
        (hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2)
        (w : ℤ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)),
        FourierPositiveInputWeight wt θ degree w p →
        (∀ d, wt d = novikovCurveDegree (masterEquivariantTarget X I) d) →
        ∀ q mb, masterFourierHatFamily X I r hr codimension g N b e degI p q mb ∈
          (borelLoopIntegerGrading F).piece
            (w - novikovCurveDegree (masterEquivariantTarget X I) q -
              (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1) := by
  intro F A H J D lat wt b degree hb θ e degI hdegI w p hp hwt q mb
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  set m : J →₀ ℕ := ((monomialEquiv e degI).symm mb).val with hm
  have hfam : masterFourierHatFamily X I r hr codimension g N b e degI p q mb =
      monomialEpsilonSign e (fun a => decide (degI a % 2 = 1)) m •
        masterFourierLoopOfInput X I r hr codimension g N b p q m := rfl
  have hθ : ∀ a : {a : ℕ // 0 < a}, θ (e.symm a) = 2 - (degI a : ℤ) := by
    intro a
    rw [hdegI a]
    show 2 - (degree (e.symm a).1 : ℤ) - 2 * ((e.symm a).2 : ℤ) =
      2 - ((degree (e.symm a).1 + 2 * (e.symm a).2 : ℕ) : ℤ)
    push_cast
    ring
  have hsum : m.sum (fun j e' => (e' : ℤ) * θ j) =
      (CountableSuperPolynomialAlgebra.monomialBidegree degI mb).1 := by
    rw [hm, monomialEquiv_symm_val, Finsupp.sum_equivMapDomain,
      monomialIndexExponent_eq]
    simp only [hθ]
    show (mb.1.mapDomain Subtype.val +
        ∑ a ∈ mb.2, Finsupp.single a.val 1).sum
        (fun a e' => (e' : ℤ) * (2 - (degI a : ℤ))) =
      mb.1.sum (fun a n => (n : ℤ) * (2 - (degI a.1 : ℤ))) +
        mb.2.sum (fun a => 2 - (degI a.1 : ℤ))
    rw [Finsupp.sum_add_index (fun a _ => by simp)
      (fun a _ b₁ b₂ => by push_cast; ring),
      Finsupp.sum_mapDomain_index (fun a => by simp)
        (fun a b₁ b₂ => by push_cast; ring),
      Finsupp.sum_finsetSum _ _ _ (fun a => by simp)
        (fun a b₁ b₂ => by push_cast; ring)]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finsupp.sum_single_index (by simp)]
    simp
  obtain ⟨a2, hlam⟩ := borelLambda_degree_two F ℂ
  have hpow : ∀ (i : Fin N) (j : ℕ),
      ∃ a : borelCohomology (ModuleCat.of ℂ ℂ) F (degree i + 2 * j),
        (borelLambda F ℂ) ^ j * b i =
          DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) _ a := by
    intro i j
    induction j with
    | zero =>
      rw [pow_zero, one_mul]
      change ∃ a : borelCohomology (ModuleCat.of ℂ ℂ) F (degree i),
        b i = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type))
          (degree i) a
      refine ⟨b i (degree i), ?_⟩
      ext k : 1
      by_cases hk : k = degree i
      · subst k
        rw [DirectSum.of_eq_same]
      · rw [hb i k hk, DirectSum.of_eq_of_ne _ _ _ hk]
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      rw [pow_succ', mul_assoc, ha, hlam, DirectSum.of_mul_of,
        show degree i + 2 * (j + 1) = 2 + (degree i + 2 * j) by omega]
      exact ⟨_, rfl⟩
  have hcomp : ∀ (i : Fin N) (c : Polynomial ℂ) (K : ℕ),
      (∀ j, c.coeff j ≠ 0 → K ≠ degree i + 2 * j) → (c • b i) K = 0 := by
    intro i c K hK
    have hsmul : (c • b i) = Polynomial.aeval (borelLambda F ℂ) c * b i := rfl
    rw [hsmul, Polynomial.aeval_eq_sum_range, Finset.sum_mul,
      DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [smul_mul_assoc]
    obtain ⟨a, ha⟩ := hpow i j
    by_cases hj : c.coeff j = 0
    · simp [hj, ha]
    · rw [ha, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (hK j hj), smul_zero]
  rw [hfam, borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff]
  intro n K hne
  have hloop : ((masterFourierLoopOfInput X I r hr codimension g N b p q m).coeff n) K = 0 := by
    rw [masterFourierLoopOfInput_coeff X I r hr codimension g N b p q m n,
      Finsupp.sum, DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro term hterm
    by_cases hzn : term.2 = n
    · rw [if_pos hzn]
      apply hcomp term.1 (p q m term) K
      intro j hj hKj
      apply hne
      have hw := ((fourierPositiveInputWeight_iff wt θ degree w p).mp hp).2
        q m term.1 term.2 j hj
      rw [hwt q, hsum, hzn] at hw
      have hKj' : (K : ℤ) = (degree term.1 : ℤ) + 2 * (j : ℤ) := by
        exact_mod_cast hKj
      linarith
    · rw [if_neg hzn]
      rfl
  rw [Polynomial.coeff_smul, DirectSum.smul_apply, hloop, smul_zero]

/-- Finiteness of the visible nonzero hat coefficients at each filtration
stage. -/
theorem masterFourierHatFamily_finite (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    ∀ (b : Module.Basis (Fin N) A H) (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
      (degI : {a : ℕ // 0 < a} → ℕ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)),
      ∀ n, {t : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap ×
            BulkMonomialIndex degI |
          masterFourierHatFamily X I r hr codimension g N b e degI p t.1 t.2 ≠ 0 ∧
          (ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)) t.1.1 < ((n + 1 : ℕ) : ℝ) ∧
          gradedNovikovBulkSurvives degI n t.2}.Finite := by
  intro F A H J D b e degI p n
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  have hE := (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
    (masterEquivariantTarget X I).structureMap
    (show AmpleRealDivisorClass (W[X.over,I]).left from
      (masterBlowup_left X.over I).symm ▸ ω)).2 (((n + 1 : ℕ) : ℝ))
  have hEvenIdx : (setOf fun a : {a : ({a : ℕ // 0 < a}) // Even (degI a)} => a.1.1 ≤ n + 1).Finite := by
    refine Set.Finite.of_injOn (f := fun a : {a : ({a : ℕ // 0 < a}) // Even (degI a)} => a.1.1)
      (t := Set.Icc 1 (n + 1)) ?_ ?_ (Set.finite_Icc 1 (n + 1))
    · intro a ha
      exact ⟨a.1.2, ha⟩
    · intro a _ b _ h
      exact Subtype.ext (Subtype.ext h)
  have hOddIdx : (setOf fun a : {a : ({a : ℕ // 0 < a}) // Odd (degI a)} => a.1.1 ≤ n + 1).Finite := by
    refine Set.Finite.of_injOn (f := fun a : {a : ({a : ℕ // 0 < a}) // Odd (degI a)} => a.1.1)
      (t := Set.Icc 1 (n + 1)) ?_ ?_ (Set.finite_Icc 1 (n + 1))
    · intro a ha
      exact ⟨a.1.2, ha⟩
    · intro a _ b _ h
      exact Subtype.ext (Subtype.ext h)
  have hEven : (setOf fun f : {a : ({a : ℕ // 0 < a}) // Even (degI a)} →₀ ℕ =>
      (∀ a, a.1.1 ≤ n + 1 → f a < n + 1) ∧ (∀ a, n + 1 < a.1.1 → f a = 0)).Finite := by
    refine Set.Finite.of_injOn
      (f := fun (f : {a : ({a : ℕ // 0 < a}) // Even (degI a)} →₀ ℕ)
        (a : {a : ({a : ({a : ℕ // 0 < a}) // Even (degI a)}) // a ∈ hEvenIdx.toFinset}) =>
        if h : f a.1 < n + 1 then (⟨f a.1, h⟩ : Fin (n + 1)) else 0)
      (t := Set.univ) ?_ ?_ Set.finite_univ
    · intro f _
      trivial
    · intro f hf g hg hfg
      ext a
      by_cases ha : a.1.1 ≤ n + 1
      · have hltf : f a < n + 1 := hf.1 a ha
        have hltg : g a < n + 1 := hg.1 a ha
        have hh := congrFun hfg ⟨a, hEvenIdx.mem_toFinset.mpr ha⟩
        simp only [dif_pos hltf, dif_pos hltg] at hh
        exact Fin.ext_iff.mp hh
      · rw [hf.2 a (by omega), hg.2 a (by omega)]
  have hOdd : (setOf fun s : Finset {a : ({a : ℕ // 0 < a}) // Odd (degI a)} =>
      ∀ a ∈ s, a.1.1 ≤ n + 1 ∧ 0 < n).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet hOddIdx.toFinset.powerset) ?_
    intro s hs
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro a ha
    exact hOddIdx.mem_toFinset.mpr (hs a ha).1
  have hB : {mb : BulkMonomialIndex degI | gradedNovikovBulkSurvives degI n mb}.Finite := by
    refine (hEven.prod hOdd).subset ?_
    intro mb hmb
    have hmb2 : gradedNovikovBulkSurvives degI n mb := hmb
    rw [gradedNovikovBulkSurvives_iff] at hmb2
    exact ⟨⟨fun a => (hmb2.1 a).1, fun a => (hmb2.1 a).2⟩, hmb2.2⟩
  exact (hE.prod hB).subset (fun t ht => ⟨ht.2.1, ht.2.2⟩)

/-- Enumeration: a positive input of weight `w` for the Novikov curve weight
is the coefficient family of a unique element of the polynomial completion. -/
theorem masterFourierHat_existsUnique (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
      ∀ (e : (Fin N ×ₗ ℕ) ≃ {a : ℕ // 0 < a})
        (degI : {a : ℕ // 0 < a} → ℕ)
        (hdegI : ∀ a, degI a = degree (e.symm a).1 + 2 * (e.symm a).2)
        (w : ℤ) (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A)),
        FourierPositiveInputWeight wt θ degree w p →
        (∀ d, wt d = novikovCurveDegree (masterEquivariantTarget X I) d) →
        ∃! f : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
            (borelLoopIntegerGrading F)
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
              (show AmpleRealDivisorClass (W[X.over,I]).left from
                (masterBlowup_left X.over I).symm ▸ ω)).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degI,
          ∀ q mb, gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ)
              (borelLoopIntegerGrading F)
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
                (show AmpleRealDivisorClass (W[X.over,I]).left from
                  (masterBlowup_left X.over I).symm ▸ ω)).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degI q mb f =
            masterFourierHatFamily X I r hr codimension g N b e degI p q mb := by
  intro F A H J D lat wt b degree hb θ e degI hdegI w p hp hwt
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) F := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  exact gradedNovikovBulkCompletion_existsUnique_of_coeff ℂ
    (borelLoopIntegerGrading F) (novikovCurveDegree (masterEquivariantTarget X I))
    ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap
      (show AmpleRealDivisorClass (W[X.over,I]).left from
        (masterBlowup_left X.over I).symm ▸ ω)).comp
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
    degI w (masterFourierHatFamily X I r hr codimension g N b e degI p)
    (masterFourierHatFamily_homogeneous X I r hr codimension g N b degree hb e degI
      hdegI w p hp hwt)
    (masterFourierHatFamily_finite X I r hr codimension g ω N b e degI p)
