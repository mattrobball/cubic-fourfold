module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.unmarked_line
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.normalized_sum
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fixed_stable_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_contracted_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_eq

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped MonObj

namespace HodgeAtoms

local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- Degenerate a single rational curve under the two commuting torus factors. -/
theorem seidelRationalCurve_invariantLimit {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (u : Pline ⟶ E.variety.over) :
    letI := E.pointsAction
    stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap u) ∈
      AddSubmonoid.closure {a | ∃ f : Pline ⟶ E.variety.over,
      (∀ (t : Bool → ℂˣ) (x : ComplexPoint Pline),
        ∃ y : ComplexPoint Pline, Point.continuousMap f y = t • Point.continuousMap f x) ∧
      a = stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)} := by
  letI := E.pointsAction
  letI := E.action
  by_cases h : (Set.range u.left).Subsingleton
  · have hspan : Ideal.span (Set.range (fun _ : Fin 2 => (1 : ℂ))) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0, rfl⟩)
    let x : ComplexPoint Pline :=
      Over.homMk (projectiveCoordinatePoint (R := ℂ) _ hspan) (by
        change _ ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ))
        rw [projectiveCoordinatePoint_toBase]
        exact Spec.map_id _)
    have he : Point.continuousMap u =
        ContinuousMap.const (ComplexPoint Pline) (Point.map u x) := by
      apply ContinuousMap.ext
      intro z
      change Point.map u z = Point.map u x
      apply complexPoint_eq_of_underlying_eq
      rw [Point.underlying_map, Point.underlying_map]
      exact h ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [he, stableMapHomologyClass_contracted_component]
    exact zero_mem _
  · obtain ⟨F⟩ := seidelStableUnmarkedLine E.variety.over u h
    obtain ⟨G, hg⟩ := seidelFixedStableLimit E.variety
      (TargetPresheafAction.ofModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift Bool))
        E.variety.over) 0 _ F
    exact seidelInvariantNormalizedSum E G hg

end HodgeAtoms
