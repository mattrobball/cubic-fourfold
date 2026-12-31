module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The canonical comparison induces a holomorphic map on complex points. -/
@[blueprint "standard_projective_comparison_complex_points_holomorphic"]
theorem standardProjectiveComparisonComplexPointsHolomorphic (n : ℕ)
    [SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom] :
    let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
    letI : SmoothOfRelativeDimension n P.hom :=
      projective_space_smooth_relative_dimension n
    let h : (standardProjectiveComparison n).hom ≫ P.hom =
        (standardProjectiveO1 n).1.hom := by
      have h1 : (standardProjectiveComparison n).hom ≫ P.hom =
          Proj.projToSpec (Fin (n + 1)) ℂ := IsPullback.isoPullback_hom_fst _
      have hProj : (standardProjectiveO1 n).1.hom =
          Proj.projToSpec (Fin (n + 1)) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (Point.map (let g : (standardProjectiveO1 n).1 ⟶ P :=
        Over.homMk (standardProjectiveComparison n).hom h; g)) := by
  let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
  have h : (standardProjectiveComparison n).hom ≫ P.hom =
      (standardProjectiveO1 n).1.hom := by
    have h1 : (standardProjectiveComparison n).hom ≫ P.hom =
        Proj.projToSpec (Fin (n + 1)) ℂ := IsPullback.isoPullback_hom_fst _
    have hProj : (standardProjectiveO1 n).1.hom =
        Proj.projToSpec (Fin (n + 1)) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  let g : (standardProjectiveO1 n).1 ⟶ P :=
    Over.homMk (standardProjectiveComparison n).hom h
  letI : SmoothOfRelativeDimension n P.hom :=
    projective_space_smooth_relative_dimension n
  exact complexPoint_map_contMDiff (standardProjectiveO1 n).1 P g n n

end HodgeAtoms
