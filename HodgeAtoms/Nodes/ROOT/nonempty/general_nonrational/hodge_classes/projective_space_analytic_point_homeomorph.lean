module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_complex_scheme_iso_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry

/-- The analytic complex-point space of a smooth projective variety whose scheme is
isomorphic to projective n-space is homeomorphic to the standard topological model of CPⁿ. -/
@[blueprint "projective_space_analytic_point_homeomorph"]
theorem projectiveSpaceAnalyticPointHomeomorph
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (hY : Nonempty (Y.scheme ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) :
    Nonempty (Y.analyticPoint ≃ₜ TauCeti.ComplexProjectiveSpace n) := by
  obtain ⟨e⟩ := projectiveComplexSchemeIsoOver ℂ Y.over n hY
  obtain ⟨hP⟩ := projectiveSpaceComplexPointsHomeomorph n
  exact ⟨(Point.isoMapHomeomorph e).trans hP⟩

end HodgeAtoms
