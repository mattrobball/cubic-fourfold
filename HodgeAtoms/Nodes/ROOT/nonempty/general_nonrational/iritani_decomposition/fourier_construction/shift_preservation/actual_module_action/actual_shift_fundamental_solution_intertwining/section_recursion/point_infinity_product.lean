module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_pullback_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.one_parameter_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_classes_surjective
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.parameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.gysin_infinity_smul
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.classes_smul
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.isLoopTorusAction

import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A two-torus class on a Seidel variety of the point restricts at infinity to a parameter polynomial,
and multiplies the fibre class by that polynomial. -/
theorem seidelPointClass_infinity_product_restricted (k : ℤ)
    (E₀ : letI := pointVarietyAction; SeidelVariety k pointVariety) (a b : ℤ) :
    letI := pointVarietyAction
    letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
    letI := E₀.pointsAction
    letI := E₀.pointsAction_continuousSMul
    letI := loopCocharacterAction a b (ComplexPoint E₀.variety.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E₀.variety.over)
    ∀ (ho : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit
          (E₀.points (seidelFibreInfinity k _ pointVarietyPoint)) (t • x) =
        t • ContinuousMap.const PUnit (E₀.points (seidelFibreInfinity k _ pointVarietyPoint)) x)
      (z : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint pointVariety.over))),
      ∃ q : Polynomial ℂ,
        borelCohomologyRingPullback (ContinuousMap.const PUnit
            (E₀.points (seidelFibreInfinity k _ pointVarietyPoint))) ho
          (torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over) (E₀.classes z)) =
          Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q ∧
        torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over)
            (E₀.classes (seidelGysinInfinity k _ 1)) *
          torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over) (E₀.classes z) =
          Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint E₀.variety.over) ℂ) q *
            torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over)
              (E₀.classes (seidelGysinInfinity k _ 1)) := by
  letI := pointVarietyAction
  letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  letI := E₀.pointsAction
  letI := E₀.pointsAction_continuousSMul
  letI := loopCocharacterAction a b (ComplexPoint E₀.variety.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E₀.variety.over)
  letI := seidelSpaceAction_continuousSMul k (ComplexPoint pointVariety.over)
  have hsub := pointVariety_complexPoint_subsingleton
  refine fun ho z => ?_
  let F := ComplexPoint pointVariety.over
  obtain ⟨f, hf⟩ := @torusBorel_parameter_of_subsingleton F _ (seidelFibreAction k F)
    (seidelFibreAction_continuousSMul k F) _ pointVarietyPoint (seidelRestrictInfinity k F z)
  refine ⟨MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
    else Polynomial.C (b : ℂ) * Polynomial.X) f, ?_, ?_⟩
  · let o : C(PUnit.{1}, ComplexPoint E₀.variety.over) :=
      ContinuousMap.const PUnit (E₀.points (seidelFibreInfinity k _ pointVarietyPoint))
    have hoT : ∀ (t : Bool → ℂˣ) (x : PUnit.{1}), o (t • x) = t • o x := by
      intro t x
      change E₀.points (seidelFibreInfinity k F pointVarietyPoint) =
        E₀.points (t • E₀.points.symm (E₀.points (seidelFibreInfinity k F pointVarietyPoint)))
      rw [E₀.points.symm_apply_apply, ← seidelFibreInfinity_equivariant]
      exact congrArg (fun w => E₀.points (seidelFibreInfinity k F w)) (Subsingleton.elim _ _)
    let s : C(PUnit.{1}, SeidelSpace k F) :=
      ContinuousMap.const PUnit (seidelFibreInfinity k F pointVarietyPoint)
    let u : C(PUnit.{1}, F) := ContinuousMap.const PUnit pointVarietyPoint
    have hsT : ∀ (t : Bool → ℂˣ) (x : PUnit.{1}), s (t • x) = t • s x := by
      intro t x
      change seidelFibreInfinity k F pointVarietyPoint = t • seidelFibreInfinity k F pointVarietyPoint
      rw [← seidelFibreInfinity_equivariant]
      exact congrArg (seidelFibreInfinity k F) (Subsingleton.elim _ _)
    have h1 : torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id o hoT (E₀.classes z) =
        torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id s hsT z := by
      rw [E₀.classes_apply]
      exact (torusBorelPullback_factor o hoT ⟨E₀.points.symm, E₀.points.symm.continuous⟩
        (fun t x => E₀.points.symm_apply_apply (t • E₀.points.symm x)) s hsT
        (fun _ => E₀.points.symm_apply_apply _) z)
    have h2 : torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id s hsT z =
        (torusBorelParameterHom Bool PUnit.{1} f).val := by
      letI := seidelFibreAction k F
      letI := seidelFibreAction_continuousSMul k F
      have huT : ∀ (t : Bool → ℂˣ) (x : PUnit.{1}), u (t • x) = t • u x :=
        fun _ _ => Subsingleton.elim _ _
      refine (torusBorelPullback_factor u huT (seidelFibreInfinity k F)
        (seidelFibreInfinity_equivariant k F) s hsT (fun _ => rfl) z).symm.trans ?_
      refine (congrArg (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id u huT)
        ((DFunLike.congr_fun (seidelRestrictInfinity_eq k F) z).symm.trans hf)).trans ?_
      exact torusBorelPullback_parameterHom u huT f
    refine (torusBorelOneParameterRestriction_pullback a b PUnit.{1} _ o hoT (E₀.classes z)).trans ?_
    rw [h1, h2]
    exact torusBorelOneParameterRestriction_parameterHom a b PUnit.{1} f
  · rw [← map_mul, ← map_mul, ← seidelGysinInfinity_restrict, hf]
    have hg := seidelGysinInfinity_smul k F f 1
    rw [mul_one] at hg
    rw [hg, E₀.classes_smul f, map_mul, torusBorelOneParameterRestriction_parameterHom]

/-- Multiplying the fibre class at infinity of a Seidel variety of the point by an equivariant class
multiplies it by the value of that class at infinity. -/
theorem seidelPointClass_infinity_product (k : ℤ)
    (E₀ : letI := pointVarietyAction; SeidelVariety k pointVariety) (a b : ℤ) :
    letI := pointVarietyAction
    letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
    letI := E₀.pointsAction
    letI := E₀.pointsAction_continuousSMul
    letI := loopCocharacterAction a b (ComplexPoint E₀.variety.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E₀.variety.over)
    ∀ (ho : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit
          (E₀.points (seidelFibreInfinity k _ pointVarietyPoint)) (t • x) =
        t • ContinuousMap.const PUnit (E₀.points (seidelFibreInfinity k _ pointVarietyPoint)) x)
      (y : BorelCohomologyRing (ComplexPoint E₀.variety.over) ℂ),
      ∃ q : Polynomial ℂ,
        borelCohomologyRingPullback (ContinuousMap.const PUnit
            (E₀.points (seidelFibreInfinity k _ pointVarietyPoint))) ho y =
          Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q ∧
        torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over)
            (E₀.classes (seidelGysinInfinity k _ 1)) * y =
          Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint E₀.variety.over) ℂ) q *
            torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over)
              (E₀.classes (seidelGysinInfinity k _ 1)) := by
  letI := pointVarietyAction
  letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  letI := E₀.action
  letI := E₀.pointsAction
  letI := E₀.pointsAction_continuousSMul
  letI := loopCocharacterAction a b (ComplexPoint E₀.variety.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E₀.variety.over)
  refine fun ho y => ?_
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint E₀.variety.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint E₀.variety.over) ℂ)).toRingHom
  have hy : y ∈ Submodule.span (Polynomial ℂ)
      (Set.range (torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over))) := by
    have h := torusBorelOneParameterRestriction_span E₀.variety E₀.isLoopTorusAction a b
    exact h ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    let := pointVarietyModObj
    obtain ⟨z, rfl⟩ := seidelClasses_surjective pointVariety E₀ w
    exact seidelPointClass_infinity_product_restricted k E₀ a b ho z
  | zero => exact ⟨0, by rw [map_zero, map_zero], by rw [mul_zero, map_zero, zero_mul]⟩
  | add y y' _ _ h h' =>
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨q', h1', h2'⟩ := h'
    exact ⟨q + q', by rw [map_add, map_add, h1, h1'], by rw [mul_add, map_add, add_mul, h2, h2']⟩
  | smul p y _ h =>
    obtain ⟨q, h1, h2⟩ := h
    refine ⟨p * q, ?_, ?_⟩
    · refine (map_mul (borelCohomologyRingPullback _ ho) (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint E₀.variety.over) ℂ) p) y).trans ?_
      rw [h1, map_mul, ← Polynomial.aeval_algHom_apply, borelCohomologyRingPullback_lambda]
    · change _ * (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint E₀.variety.over) ℂ) p * y) = _
      rw [← mul_assoc, ← (borelLambda_aeval_commute _ p _).eq, mul_assoc, h2, map_mul, mul_assoc]

end HodgeAtoms
