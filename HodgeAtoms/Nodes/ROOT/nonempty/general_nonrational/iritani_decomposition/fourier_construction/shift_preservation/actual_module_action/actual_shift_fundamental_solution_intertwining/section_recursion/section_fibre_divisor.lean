module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.insertion_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_nonzero.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_glue
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.weight_one_hyperplane
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_divisor_class.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.trivial_weight
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public noncomputable section
attribute [local instance high] SubMulAction.mulAction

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
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "HE[" k ", " Y "]" => torusBorelCohomology Bool (SeidelSpace k (ComplexPoint (Y).over))

/-- The class of the fibre over zero can be removed from an invariant of the Seidel bundle in a
section class. -/
@[blueprint "HodgeAtoms.seidelSection_fibre_divisor"]
theorem seidelSection_fibre_divisor (k : ℤ) (action : IsRankOneTorusAction Y)
    (E : SeidelVariety k Y) (ε : effectiveNumericalCurveClasses E.variety.structureMap)
    (sec : EquivariantNumericalCurveGroup Y.over) (hε : E.IsSectionClass ε sec) :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let GW (ε : effectiveNumericalCurveClasses E.variety.structureMap)
        (v : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))) : P :=
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε v.get
    ∀ (x : torusBorelCohomology Bool (ComplexPoint E.variety.over))
      (w : List (torusBorelCohomology Bool (ComplexPoint E.variety.over))),
      GW ε (x :: E.classes (seidelGysinZero k (ComplexPoint Y.over) 1) :: w) = GW ε (x :: w) := by
  letI := E.action
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  refine fun x w => ?_
  have hchar : ∀ a b : ℤ,
      letI := loopCocharacterAction a b (ComplexPoint E.variety.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E.variety.over)
      equivariantDegreeTwoCharacter E.variety
        (torusBorelOneParameterRestriction a b (ComplexPoint E.variety.over)
          (E.classes (seidelGysinZero k (ComplexPoint Y.over) 1)) 2) ε = 1 := by
    intro a b
    letI := loopCocharacterAction a b (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint E.variety.over)
    obtain ⟨_, _, c, hc, hproj, _⟩ := (E.isSectionClass_iff ε sec).mp hε
    let L := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI : SmoothOfRelativeDimension 1 L.hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective L.hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 L.left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace L.left := projective_line_connected
    let π : C(ComplexPoint E.variety.over, ComplexPoint L) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint L)).comp
          ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    obtain ⟨φ,hφ,q,hq,hd⟩ := seidelSpineBase 1 (Or.inr rfl)
    have hs : ∀ (t : ℂˣ) (v : SeidelVector), φ (t • v) = t • φ v := by
      intro t v
      apply Subtype.ext
      rw [hφ,zpow_one]
      rfl
    have hp : ∀ v y, (TopCat.ofHom π ≫ q) (E.points (seidelMk k v y)) =
        TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit := by
      intro v y
      change q (ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm (E.points (seidelMk k v y))))) = _
      rw [E.points.symm_apply_apply,seidelProjection_mk]
      exact hq v
    obtain ⟨h₁,hₘ,hcont,hweight⟩ := equivariantFirstChernClass_trivial_weight_one
      (Y := PUnit.{1}) (fun _ _ => rfl)
    have hpair := seidelSpinePairing 1 q hd h₁ hₘ hcont
    rw [equivariantDivisorPairing_apply, hweight, Int.cast_one] at hpair
    letI : IsLocallyNoetherian E.variety.over.left := inferInstanceAs (IsLocallyNoetherian E.variety.scheme)
    letI : LocallyOfFiniteType (E.variety.over.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (LocallyOfFiniteType E.variety.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim E.variety.over.left) E.variety.over.hom :=
      inferInstance
    letI : SecondCountableTopology (ComplexPoint E.variety.over) :=
      ComplexPoint.secondCountableTopology E.variety.over
    refine (equivariantDegreeTwoCharacter_apply E.variety _ ε).trans ?_
    rw [seidelFibreDivisorClass E φ hs a b (TopCat.ofHom π ≫ q) hp]
    refine (numericalPairing_represented_singularKronecker E.variety.over
      (TopologicalSpace.dim E.variety.over.left) ε _ c hc).symm.trans ?_
    refine (singularKronecker_integralToComplexHomology_naturality (TopCat.ofHom π ≫ q)
      (borelLambda PUnit.{1} ℂ 2) (IntegralKronecker.homologyComparison _ 2 c)).trans ?_
    have he : homologyMap ℤ 2 (TopCat.ofHom π ≫ q) (IntegralKronecker.homologyComparison _ 2 c) =
        homologyMap ℤ 2 q (Classical.choose (integral_complex_fundamental_class 1 L)) := by
      rw [homologyMap_comp, LinearMap.comp_apply]
      exact congrArg (homologyMap ℤ 2 q) hproj
    exact (congrArg (fun z => (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation PUnit.{1} 2) ℂ 2 (borelLambda PUnit.{1} ℂ 2)).hom
        (integralToComplexHomology _ 2 z)) he).trans hpair
  have hdeg : E.classes (seidelGysinZero k (ComplexPoint Y.over) 1)
      ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) 2 := by
    have h1 : (1 : SeidelFibreCohomology 0 (ComplexPoint Y.over))
        ∈ (seidelFibreGrading 0 (ComplexPoint Y.over)).piece 0 := by
      letI := seidelFibreAction 0 (ComplexPoint Y.over)
      unfold seidelFibreGrading
      rw [torusBorelGrading_piece]
      rw [torusBorelDegree_mem_iff]
      intro n j hj
      have hj0 : j ≠ 0 := by exact_mod_cast hj
      have h : (1 : torusBorelCohomology Bool (ComplexPoint Y.over)).val n = 1 := rfl
      rw [h, DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hj0]
    have h2 := seidelGysinZero_mem_degree k (ComplexPoint Y.over) h1
    exact SeidelVariety.classes_mem_degree E h2
  have hε0 : ε ≠ 0 := SeidelVariety.isSectionClass_ne_zero E hε
  simpa using torusGromovWitten_list_divisor E.variety E.isLoopTorusAction ε
    (E.classes (seidelGysinZero k (ComplexPoint Y.over) 1)) hdeg 1 hchar [x] w
    (Or.inl hε0) (by simp)

end HodgeAtoms
