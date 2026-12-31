module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_nilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character_effective
import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_divisor_leading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_solution_single_recursion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.restriction_weight_separation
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


/-- The ordered solution without letters, in a class on whose effective summands a character
vanishes, maps classes
supported on one fixed component to classes that vanish on every fixed component where the weight of
the character is different. -/
@[blueprint "HodgeAtoms.borelWordSolution_component_vanishing"]
theorem borelWordSolution_component_vanishing :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing F[X, I] ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D[X, I] → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W[X, I] B cor →
      ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (p : D[X, I]) (i j : Fin 3),
      (∀ p₁ p₂ : D[X, I], p₁ + p₂ = p →
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[p₁] = 0) →
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] i) 1) ≠
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) 1) →
      ∀ a ∈ masterComponentSupport X I g i,
      let y := masterBorelRestrictionHom X.over I g (borelWordSolution W[X, I] B cor p [] a)
      (j = 0 → y.1 = 0) ∧ (j = 1 → y.2.1 = 0) ∧ (j = 2 → y.2.2 = 0) := by
  intro H B cor hin ξ p i j hp hne a ha
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : Module (Polynomial ℂ) H := Module.compHom _
    (Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ)).toRingHom
  have action : IsRankOneTorusAction W[X, I] := masterTarget_action_coordinates g
  let h : H := DirectSum.of (fun k : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] k : Type)) 2 ξ
  let c := masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
    (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] i) 1)
  let t : Polynomial ℂ := Polynomial.C c * Polynomial.X
  let u := h - c • borelLambda F[X, I] ℂ
  let d := algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true : P) t)
  let v : L[X, I] := (1 : A) ⊗ₜ[P] (Polynomial.C h : BorelLoopCohomologyRing F[X, I] ℂ) -
    algebraMap A L[X, I] d
  let f := borelWordSolution W[X, I] B cor p []
  have hchar : equivariantDegreeTwoCharacter W[X, I] ξ p = 0 :=
    (masterCurveDegreeTwoCharacter_effective X I r hr hcodim g ξ p).symm.trans
      (hp p 0 (add_zero p))
  have hcomm (b : H) : f (h * b) =
      ((1 : A) ⊗ₜ[P] (Polynomial.C h : BorelLoopCohomologyRing F[X, I] ℂ)) * f b := by
    have hrec := borelWordSolution_single_recursion X I g B cor hin ξ p
      (fun e q he => borelWordSolution_divisor_leading X I r hr hcodim g B cor hin ξ e
        (hp e q he)) b
    have hdiv := borelWordSolution_divisor W[X, I] action B cor hin ξ p b
    rw [hchar, map_zero, zero_mul, map_zero] at hdiv
    exact (hrec.symm.trans hdiv).trans (congrArg (· * f b) (zero_add _))
  have hadd (b b' : H) : f (b + b') = f b + f b' :=
    (borelWordSolution_linear W[X, I] action B cor hin p [] b b' t).1
  have hzero : f 0 = 0 := by
    have e := hadd 0 0
    rw [add_zero] at e
    exact add_eq_left.mp e.symm
  have hshift (b : H) : f (u * b) = v * f b := by
    have hs : t • b = (c • borelLambda F[X, I] ℂ) * b := by
      change Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ) t * b = _
      rw [show t = Polynomial.C c * Polynomial.X from rfl, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.smul_def c]
    have hlin : f (t • b) = d • f b :=
      (borelWordSolution_linear W[X, I] action B cor hin p [] b b t).2.1
    apply add_right_cancel (b := f (t • b))
    rw [← hadd, hs, show u = h - c • borelLambda F[X, I] ℂ from rfl, sub_mul,
      sub_add_cancel, hcomm, ← hs, hlin.trans (Algebra.smul_def d (f b))]
    unfold v
    rw [sub_mul, sub_add_cancel]
  obtain ⟨n, hn⟩ := masterComponentSupport_nilpotent X I r hr hcodim g
  have hpow (m : ℕ) : f (u ^ m * a) = v ^ m * f a := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
    | succ m ih => rw [pow_succ', pow_succ', mul_assoc, mul_assoc, hshift, ih]
  apply masterRestriction_weight_separation X I r hr hcodim g ξ c j hne n (f a)
  change v ^ n * f a = 0
  rw [← hpow, show u ^ n * a = 0 from hn ξ i a ha, hzero]

end HodgeAtoms
