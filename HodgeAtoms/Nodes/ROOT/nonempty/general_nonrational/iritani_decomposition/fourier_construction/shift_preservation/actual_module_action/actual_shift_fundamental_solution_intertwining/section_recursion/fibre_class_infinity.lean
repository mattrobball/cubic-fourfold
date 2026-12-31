module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_class_zero_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_torus_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_class_infinity_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_class_infinity
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_dim_eq.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_pushforward_injective

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- Invariants of the Seidel bundle in classes of the fibre over infinity, with one insertion
pushed forward from that fibre, are invariants of the fibre. -/
@[blueprint "HodgeAtoms.seidel_fibre_class_infinity"]
theorem seidel_fibre_class_infinity (k : ℤ) (action : IsRankOneTorusAction Y) (E : SeidelVariety k Y)
    (j : Y.over ⟶ E.variety.over)
    (hj : ∀ y, Point.map j y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))
    [IsClosedImmersion j.left] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (a : SeidelFibreCohomology k (ComplexPoint Y.over))
    (x : Fin n → torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))) :
    (letI := E.action
     letI := E.pointsAction
     letI := E.pointsAction_continuousSMul
     torusGromovWitten E.variety E.isLoopTorusAction (n + 1)
      (numericalInclusionPushforward j.left (Over.w j) d)
      (Fin.cons (E.classes (seidelGysinInfinity k (ComplexPoint Y.over) a)) (fun i => E.classes (x i)))) =
    (letI := seidelFibreModObj k Y
     letI := seidelFibreAction k (ComplexPoint Y.over)
     letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
     torusGromovWitten Y (seidelFibre_isLoopTorusAction_public k Y action) (n + 1) d
      (Fin.cons a (fun i => seidelRestrictInfinity k (ComplexPoint Y.over) (x i)))) := by
  classical
  obtain ⟨α, rfl⟩ := seidelRestrictInfinity_surjective k (ComplexPoint Y.over) a
  have hYact := seidelFibre_isLoopTorusAction_public k Y action
  have hinj := seidelFibre_pushforward_injective k Y action E _ j
    (fun y => (hj y).trans (congrArg E.points (seidelFibreInfinity_apply k _ y)))
  let := pointVarietyModObj
  let := pointVarietyAction
  have : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  have hpts := pointVariety_complexPoint_subsingleton
  obtain ⟨E₀⟩ := seidelVariety_nonempty k pointVariety (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨f, hf, hfl, hfp⟩ := E.exists_pointProjection E₀
  let fc : C(ComplexPoint E.variety.over, ComplexPoint E₀.variety.over) :=
    (complexAnalytification.map f).hom
  let jc : C(ComplexPoint Y.over, ComplexPoint E.variety.over) := (complexAnalytification.map j).hom
  have hfc : ∀ x, fc x = Point.map f x := fun _ => rfl
  have hjc : ∀ y, jc y = Point.map j y := fun _ => rfl
  have hg : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
      ContinuousMap.const (ComplexPoint Y.over) pointVarietyPoint (t • y) =
        t • ContinuousMap.const (ComplexPoint Y.over) pointVarietyPoint y :=
    fun _ _ => Subsingleton.elim _ _
  have cart := E.isPullback_fibreInfinity E₀ pointVarietyPoint (fun _ => Subsingleton.elim _ _) f hfp j hj
  have h1 := E.classes_gysinInfinity_restrict E₀ (ContinuousMap.const _ pointVarietyPoint) hg fc hfp α
  have h2 := E.pullback_fibreInfinity_classes jc hj
  have hfT := E.map_smul_points E₀ (ContinuousMap.const _ pointVarietyPoint) hg fc hfp
  have hjT := E.fibreInfinity_smul jc hj
  have ho : letI := E₀.pointsAction
      ∀ t : Bool → ℂˣ, t • E₀.points (seidelFibreInfinity k _ pointVarietyPoint) =
        E₀.points (seidelFibreInfinity k _ pointVarietyPoint) := fun t =>
    (E₀.smul_points t _).trans (congrArg E₀.points
      ((seidelFibreInfinity_equivariant k _ t _).symm.trans
        (congrArg (seidelFibreInfinity k _) (Subsingleton.elim _ _))))
  have hη := seidelPointClass_infinity k E₀
  have hC := E₀.isLoopTorusAction
  have hE := E.isLoopTorusAction
  have hdim := E₀.dim_eq.trans (congrArg (· + 1) pointVariety_dim)
  let := E.action
  let := E.pointsAction
  have := E.pointsAction_continuousSMul
  let := E₀.action
  let := E₀.pointsAction
  have := E₀.pointsAction_continuousSMul
  let := seidelFibreModObj k Y
  let := seidelFibreAction k (ComplexPoint Y.over)
  have := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
  have key := torusGromovWitten_smooth_fibre E.variety Y E₀.variety hE hYact hC hdim f j _ cart hfl
    fc hfc hfT jc hjc hjT ho (E₀.classes (seidelGysinInfinity k _ 1)) hη hinj n d (E.classes α)
    (fun i => E.classes (x i))
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg (fun z => torusGromovWitten E.variety hE (n + 1)
      (numericalInclusionPushforward j.left (Over.w j) d) (Fin.cons z fun i => E.classes (x i))) h1
  · refine congrArg (torusGromovWitten Y hYact (n + 1) d) ?_
    exact congrArg₂ (fun z w => (Fin.cons z w : Fin (n + 1) →
      torusBorelCohomology Bool (ComplexPoint Y.over))) (h2 α) (funext fun i => h2 (x i))

end HodgeAtoms
