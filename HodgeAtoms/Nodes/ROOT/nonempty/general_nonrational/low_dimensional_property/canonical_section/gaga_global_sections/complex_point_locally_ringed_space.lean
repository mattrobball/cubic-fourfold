module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.AnalyticSpace.KSpace.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex points of a smooth complex scheme of relative dimension `d`, with their analytic
topology and the sheaf of holomorphic functions, as a locally ringed space. The sheaf and its
local stalks are those of the analytic manifold of complex points, supplied by the general
manifold construction rather than assembled here. -/
@[blueprint "complex_point_locally_ringed_space"]
noncomputable def complexPointLocallyRingedSpace
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    LocallyRingedSpace.{0} :=
  (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (Fin d → ℂ) (ComplexPoint Y)).toLocallyRingedSpace

end HodgeAtoms
