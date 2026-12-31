module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.three_point_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_infinity_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_infinity_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.action_restrict
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_dim_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.isLoopTorusAction
public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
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

/-- On the Seidel variety of the point, integration against the pushforward of the unit from infinity is evaluation at infinity, for every one-parameter subgroup. -/
@[blueprint "HodgeAtoms.seidelPointClass_infinity"]
theorem seidelPointClass_infinity (k : ℤ) (E₀ : letI := pointVarietyAction; SeidelVariety k pointVariety)
    (a b : ℤ) :
    letI := pointVarietyAction
    letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
    letI := E₀.action
    letI := E₀.pointsAction
    letI := E₀.pointsAction_continuousSMul
    letI : ModObj (T₁).X E₀.variety.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom E₀.variety.over
    letI := loopCocharacterAction a b (ComplexPoint E₀.variety.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E₀.variety.over)
    ∀ (ho : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit
          (E₀.points (seidelFibreInfinity k _ pointVarietyPoint)) (t • x) =
        t • ContinuousMap.const PUnit (E₀.points (seidelFibreInfinity k _ pointVarietyPoint)) x)
      (y : BorelCohomologyRing (ComplexPoint E₀.variety.over) ℂ) (q : Polynomial ℂ),
      borelCohomologyRingPullback (ContinuousMap.const PUnit
          (E₀.points (seidelFibreInfinity k _ pointVarietyPoint))) ho y =
        Polynomial.aeval (borelLambda PUnit ℂ) q →
      IsGeometricBorelDescendantValue E₀.variety 3 0
        ![torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over)
          (E₀.classes (seidelGysinInfinity k _ 1)), y, 1] (fun _ => 0) q := by
  letI := pointVarietyAction
  letI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  letI := E₀.action
  letI := E₀.pointsAction
  letI := E₀.pointsAction_continuousSMul
  letI : ModObj (T₁).X E₀.variety.over :=
    Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom E₀.variety.over
  letI := loopCocharacterAction a b (ComplexPoint E₀.variety.over)
  letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E₀.variety.over)
  refine fun ho y q hy => ?_
  obtain ⟨q', h1, h2⟩ := seidelPointClass_infinity_product k E₀ a b ho y
  obtain rfl : q' = q := borelLambda_aeval_punit_injective (h1.symm.trans hy)
  have h := IsGeometricBorelDescendantValue.of_top E₀.variety
    (isLoopTorusAction_restrict E₀.variety E₀.isLoopTorusAction a b) _
    (by
      rw [E₀.dim_eq, pointVariety_dim]
      exact seidelPointClass_infinity_degree k E₀ a b) 1 (seidelPointClass_infinity_integral k E₀ a b)
    ![torusBorelOneParameterRestriction a b (ComplexPoint E₀.variety.over)
      (E₀.classes (seidelGysinInfinity k _ 1)), y, 1] q'
    (by simpa [List.ofFn_succ] using h2)
  rwa [Polynomial.C_1, mul_one] at h

end HodgeAtoms
