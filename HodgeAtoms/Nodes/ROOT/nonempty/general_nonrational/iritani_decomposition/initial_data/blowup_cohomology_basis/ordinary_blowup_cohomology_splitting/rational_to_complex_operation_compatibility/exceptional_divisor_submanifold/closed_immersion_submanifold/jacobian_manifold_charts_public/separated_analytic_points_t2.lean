module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Hironaka.Manifold.AdaptedChart
public import Hironaka.Manifold.Submanifold.Charts
public import TauCeti.RingTheory.Kaehler.FormallyEtale

import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_private.helpers_0

@[expose] public section

open CategoryTheory Topology AlgebraicGeometry
open scoped Manifold ContDiff AlgebraicGeometry TensorProduct

namespace HodgeAtoms


/-- The analytic topology on complex points of a separated complex scheme is Hausdorff. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.separated_analytic_points_t2"]
theorem separated_analytic_points_t2
    (Y : Over (Spec ↧ℂ)) [IsSeparated Y.hom] :
    @T2Space (ComplexPoint Y) Point.analyticTopology := by
  rw [t2_iff_isClosed_diagonal]
  let Z : Over (Spec ↧ℂ) :=
    Over.mk (Limits.pullback.fst Y.hom Y.hom ≫ Y.hom)
  let d : Y ⟶ Z := Over.homMk (Limits.pullback.diagonal Y.hom) (by
    simp [Z])
  have hd : d.left = Limits.pullback.diagonal Y.hom := rfl
  obtain ⟨e, he⟩ := complex_point_pullback_homeomorph_product Y d hd
  have hd_closed : IsClosedImmersion d.left := by
    rw [hd]
    infer_instance
  have hclosed : IsClosed (Set.range (Point.map d)) :=
    @ComplexPoint.isClosed_range_map_of_closedImmersion Y Z d hd_closed
  have hset : e '' Set.range (Point.map d) = Set.diagonal (ComplexPoint Y) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨z, ⟨w, rfl⟩, right⟩
      have hfirst : w = x := by simpa [he w] using congrArg Prod.fst right
      have hsecond : w = y := by simpa [he w] using congrArg Prod.snd right
      change x = y
      exact hfirst.symm.trans hsecond
    · intro hxy
      change x = y at hxy
      subst y
      refine ⟨Point.map d x, ⟨x, rfl⟩, ?_⟩
      exact he x
  rw [← hset]
  exact e.isClosedMap _ hclosed

/-! The projective cover in Chow's lemma is used only on complex points here.  The admitted
proposition records that the actual cover is a proper projective-algebraic domination; compactness
is then proved from the existing projective analytification result. -/

/-! Proper complex schemes admit projective algebraic dominations by Chow's lemma.  The induced
map on complex points is continuous, and its source is compact by projective analytification. -/





end HodgeAtoms
