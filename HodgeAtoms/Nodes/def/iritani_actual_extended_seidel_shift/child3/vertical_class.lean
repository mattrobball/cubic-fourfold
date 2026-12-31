module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.rational_lift
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.rational_fibre.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.vertical_images
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_homology.api

public noncomputable section

open AlgebraicTopology.Singular
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

attribute [local instance high] SubMulAction.mulAction
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- An invariant vertical rational curve gives an ordinary effective class. -/
theorem seidelVerticalRationalClass {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    (f : Pline ⟶ E.variety.over)
    (hf : letI := E.pointsAction
      (∀ (t : Bool → ℂˣ) (x : ComplexPoint Pline),
        ∃ y : ComplexPoint Pline, Point.continuousMap f y = t • Point.continuousMap f x))
    (hv : let a := fun x : ComplexPoint Pline => E.points.symm (Point.continuousMap f x)
      let π := seidelProjection k (ComplexPoint Y.over)
      ∀ x y, π (a x) = π (a y)) :
    let c := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)
    ∃ b : borelGeneratedCurveSubgroup Y.over,
      b.val = homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c) ∧
      ∃ d : ↥(projectiveEffectiveCurveHomology Y.over),
        (QuotientAddGroup.mk b : EquivariantNumericalCurveGroup Y.over) =
          ordinaryEquivariantCurveClass Y.over d := by
  letI : (Pline).left.Over S := ⟨(Pline).hom⟩
  haveI : (Pline).left.IsCurveOver ℂ := projectiveLine_isCurveOver
  haveI : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  haveI : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 _
  letI := E.pointsAction
  let D := Set.range (Point.continuousMap f)
  have ht : ∀ t : Bool → ℂˣ, ∀ z ∈ D, t • z ∈ D := by
    rintro t _ ⟨x,rfl⟩
    exact hf t x
  have hend := seidelVerticalImage_subset_end E D ht (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hv x y)
  obtain ⟨v,hv',h⟩ : ∃ v : SeidelVector, (v = seidelZeroVector ∨ v = seidelInfinityVector) ∧
      ∀ x, ∃ y, E.points (seidelMk k v y) = Point.map f x := by
    rcases hend with h | h
    · refine ⟨seidelZeroVector,Or.inl rfl,fun x => ?_⟩
      obtain ⟨y,hy⟩ := h (show Point.continuousMap f x ∈ D from ⟨x,rfl⟩)
      exact ⟨y,by rw [← seidelFibreZero_apply]; exact hy⟩
    · refine ⟨seidelInfinityVector,Or.inr rfl,fun x => ?_⟩
      obtain ⟨y,hy⟩ := h (show Point.continuousMap f x ∈ D from ⟨x,rfl⟩)
      exact ⟨y,by rw [← seidelFibreInfinity_apply]; exact hy⟩
  obtain ⟨i,g,hi,hg⟩ := seidelRationalFibreLift E f v h
  let j := TopCat.ofHom (Point.continuousMap i)
  refine seidelRationalFibreImage Y.over E.variety.over f g j (E.toBorel φ hφ) ?_
    (seidelFibreHomology E φ hφ j ?_)
  · intro x
    rw [← hg]
    exact (Category.assoc x g i).symm
  · rcases hv' with rfl | rfl
    · left
      intro y
      rw [seidelFibreZero_apply]
      exact hi y
    · right
      intro y
      rw [seidelFibreInfinity_apply]
      exact hi y

end HodgeAtoms
