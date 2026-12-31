module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_geometrically_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.standard_three_point_projective_line_sections_disjoint

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

/-- Geometry of the three standard sections of the projective line over the complex point. -/
@[blueprint "standard_three_point_projective_line"]
theorem standardThreePoint_projectiveLine :
    let S := Spec (CommRingCat.of ℂ)
    let line := ProjectiveSpace.toBase (Fin 2) S
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    IsProper line ∧ SmoothOfRelativeDimension 1 line ∧ GeometricallyConnected line ∧
      GenusZero line ∧ Pairwise (fun i j => Disjoint (Set.range (marks i)) (Set.range (marks j))) := by
  dsimp only
  exact ⟨ProjectiveSpace.toBaseProper (Fin 2) (Spec (CommRingCat.of ℂ)),
    HodgeAtoms.projective_space_smooth_relative_dimension 1,
    HodgeAtoms.relativeLineGeometricallyConnected (σ := Fin 2) (Spec (CommRingCat.of ℂ)),
    HodgeAtoms.relativeLineGenusZero (Spec (CommRingCat.of ℂ)),
    HodgeAtoms.standardThreePointProjectiveLine_sectionsDisjoint⟩

end HodgeAtoms
