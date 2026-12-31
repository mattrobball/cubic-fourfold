module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass.add.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.smul_first.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.gysin_zero_smul
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.gysin_infinity_smul
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.parameter_shift.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The section invariants are additive in the two end classes, and the equivariant parameter comes
out of the ends with the weights of the two fixed fibres. -/
@[blueprint "HodgeAtoms.seidelWordSection_semilinear"]
theorem seidelWordSection_semilinear (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    let sec := seidelWordSection X I r hr hcodim g k
    ∀ (d : MasterCurveCoordinate N₁[X.over]) (a a' b b' : H) (w : List H) (p : Polynomial ℂ),
      sec d (a + a') w b = sec d a w b + sec d a' w b ∧
      sec d a w (b + b') = sec d a w b + sec d a w b' ∧
      sec d (p • a) w b = Polynomial.aeval (MvPolynomial.X true : P) p * sec d a w b ∧
      sec d a w (p • b) = Polynomial.aeval
        (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) p *
          sec d a w b := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  letI := seidelFibreAction 0 F[X, I]
  letI := seidelFibreAction_continuousSMul 0 F[X, I]
  intro H sec d a a' b b' w p
  have hsec : seidelWordSection X I r hr hcodim g k =
      fun d a w b =>
        (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)).sectionCorrelator
          ((masterCurveCoordinates X.over I r hr hcodim g).symm d)
          (seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] a) ::
            w.map (seidelBulkLift k F[X, I]) ++
            [seidelGysinInfinity k F[X, I]
              (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))]) :=
    seidelWordSection_eq X I r hr hcodim g k
  simp only [sec, hsec]
  set E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g) with hEdef
  set σ := (masterCurveCoordinates X.over I r hr hcodim g).symm d with hσdef
  have hfin : {ε : effectiveNumericalCurveClasses E.variety.structureMap |
      E.IsSectionClass ε σ}.Finite :=
    (E.section_subsingleton (masterTarget_action_coordinates g)
      (masterEquivariantNumericalPairing X.over I r hr hcodim g) σ).finite
  have hgen : seidelFibrePullback 0 F[X, I] (borelLambda F[X, I] ℂ) =
      (torusBorelParameterHom Bool F[X, I] (MvPolynomial.X true)).val := by
    have h1 := seidelFibreFromLoop_zero_parameterHom F[X, I] (MvPolynomial.X true)
    rw [borelLoopAlgebra_algebraMap_X_true, seidelFibreFromLoop_apply] at h1
    simpa using h1
  have hpull : ∀ (q : Polynomial ℂ) (x : BorelCohomologyRing F[X, I] ℂ),
      seidelFibrePullback 0 F[X, I] (q • x) =
        (torusBorelParameterHom Bool F[X, I]
          (Polynomial.aeval (MvPolynomial.X true : P) q)).val *
          seidelFibrePullback 0 F[X, I] x := by
    intro q x
    have hsmul : q • x = (Polynomial.aeval (borelLambda F[X, I] ℂ) q) * x := rfl
    rw [hsmul, map_mul]
    congr 1
    have hex : (seidelFibrePullback 0 F[X, I]).comp
          (Polynomial.aeval (borelLambda F[X, I] ℂ)) =
        (Subalgebra.val (Subalgebra.center ℂ (torusBorelCohomology Bool F[X, I]))).comp
          ((torusBorelParameterHom Bool F[X, I]).comp
            (Polynomial.aeval (MvPolynomial.X true : P))) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X]
      exact hgen
    exact DFunLike.congr_fun hex q
  have hshift : ∀ q : Polynomial ℂ,
      seidelParameterShift k (Polynomial.aeval (MvPolynomial.X true : P) q) =
        Polynomial.aeval
          (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) q := by
    intro q
    have hex : (seidelParameterShift k).comp (Polynomial.aeval (MvPolynomial.X true : P)) =
        Polynomial.aeval
          (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) := by
      apply Polynomial.algHom_ext
      simp [seidelParameterShift_X_true]
    exact DFunLike.congr_fun hex q
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hadd : seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] (a + a')) =
        seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] a) +
          seidelGysinZero k F[X, I] (seidelFibrePullback 0 F[X, I] a') := by
      simp [map_add]
    rw [hadd]
    exact E.sectionCorrelator_add σ hfin [] _ _ _
  · have hadd : seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] (b + b'))) =
        seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b)) +
          seidelGysinInfinity k F[X, I]
            (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b')) := by
      simp [map_add]
    rw [hadd]
    exact E.sectionCorrelator_add σ hfin _ [] _ _
  · rw [hpull p a, seidelGysinZero_smul]
    exact E.sectionCorrelator_smul_first σ _ _ _
  · rw [hpull p b, seidelTransport_semilinear, seidelGysinInfinity_smul, hshift p]
    exact E.sectionCorrelator_smul_last σ _ _ _

end HodgeAtoms
