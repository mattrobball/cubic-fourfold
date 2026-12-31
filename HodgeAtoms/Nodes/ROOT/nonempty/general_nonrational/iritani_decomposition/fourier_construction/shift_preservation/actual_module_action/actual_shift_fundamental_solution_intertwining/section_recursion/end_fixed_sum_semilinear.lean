module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_fixed_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_semilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_linear
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api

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


/-- The fixed-component side without letters is additive in the two classes, and the equivariant
parameter comes out of the ends with the weights of the two fixed fibres. -/
@[blueprint "HodgeAtoms.seidelEndFixedSum_semilinear"]
theorem seidelEndFixedSum_semilinear (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (d : MasterCurveCoordinate N₁[X.over]) (a a' b b' : H) (p : Polynomial ℂ),
      let R := seidelEndFixedSum X I r hr hcodim g k B cor
      R d (a + a') b = R d a b + R d a' b ∧
      R d a (b + b') = R d a b + R d a b' ∧
      R d (p • a) b = algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) p) * R d a b ∧
      R d a (p • b) = algebraMap P A (Polynomial.aeval
        (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) p) *
          R d a b := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F[X, I] ℂ) := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  intro H B cor hin d a a' b b' p R
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  have lin := fun q => borelWordSolution_linear W[X, I] action B cor hin q []
  have form := fun j => seidelComponentForm_semilinear X I r hr hcodim g k j
  have par : homogeneousParameterTranslationAlgEquiv ℂ k (homogeneousParameterNegateZ ℂ
      (algebraMap P A (Polynomial.aeval (MvPolynomial.X true : P) p))) =
      algebraMap P A (Polynomial.aeval
        (MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false : P) p) := by
    have hC (c : ℂ) : algebraMap P A (MvPolynomial.C c) = algebraMap ℂ A c :=
      (IsScalarTower.algebraMap_apply ℂ P A c).symm
    induction p using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, hC, AlgEquiv.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc]
      simp only [map_mul] at ih ⊢
      rw [ih]
      congr 1
      rw [Polynomial.aeval_X, Polynomial.aeval_X, homogeneousParameterNegateZ_algebraMap,
        MvPolynomial.aeval_X, if_pos rfl]
      exact (homogeneousParameterTranslationAlgEquiv_apply ℂ k).2.1
  simp only [R, seidelEndFixedSum_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    rw [(lin q.1 a a' p).1]
    exact (form j _ _ _ 0 0).1
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    rw [(lin q.2 b b' p).1]
    exact (form j _ 0 _ _ 0).2.1
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    rw [(lin q.1 a a' p).2.1]
    exact (form j _ 0 _ 0 _).2.2.1
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    rw [(lin q.2 b b' p).2.1, ← par]
    exact (form j _ 0 _ 0 _).2.2.2

end HodgeAtoms
