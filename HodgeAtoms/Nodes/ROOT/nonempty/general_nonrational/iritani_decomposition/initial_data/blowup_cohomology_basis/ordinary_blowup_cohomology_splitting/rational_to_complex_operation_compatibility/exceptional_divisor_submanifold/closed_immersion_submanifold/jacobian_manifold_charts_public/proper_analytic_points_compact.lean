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



/-! The projective cover in Chow's lemma is used only on complex points here.  The admitted
proposition records that the actual cover is a proper projective-algebraic domination; compactness
is then proved from the existing projective analytification result. -/

/-! Proper complex schemes admit projective algebraic dominations by Chow's lemma.  The induced
map on complex points is continuous, and its source is compact by projective analytification. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_analytic_points_compact"]
theorem proper_analytic_points_compact
    (Y : Over (Spec ↧ℂ)) [IsProper Y.hom] :
    @CompactSpace (ComplexPoint Y) Point.analyticTopology := by
  classical
  obtain ⟨T, hT, f, _, hsurj⟩ := proper_compactness_cover_descent Y
  let hTcompact : CompactSpace (ComplexPoint T) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := T) (h := hT)
  have hcompact : IsCompact (Set.range (Point.map f)) :=
    @isCompact_range (ComplexPoint T) (ComplexPoint Y) Point.analyticTopology
      Point.analyticTopology hTcompact (Point.map f)
      (Point.continuousMap f).continuous
  have hrange : Set.range (Point.map f) = Set.univ := Set.range_eq_univ.mpr hsurj
  exact ⟨by simpa [hrange] using hcompact⟩





end HodgeAtoms
