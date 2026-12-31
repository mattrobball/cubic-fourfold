module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.LocallyContractible
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveLocallyContractible

public section

/-- A topological manifold is locally contractible. -/
@[blueprint "topological_manifold_locally_contractible"]
theorem HodgeAtoms.topologicalManifold_locallyContractible
    {d : ℕ} (T : Type*) [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] : LocallyContractibleSpace T := by
  have hModel : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin d)) :=
    AlgebraicGeometry.ComplexPoint.normedSpace_stronglyLocallyContractibleSpace
  have hT : StronglyLocallyContractibleSpace T :=
    @AlgebraicGeometry.ComplexPoint.ChartedSpace.stronglyLocallyContractibleSpace
      (EuclideanSpace ℝ (Fin d)) T _ _ ‹ChartedSpace (EuclideanSpace ℝ (Fin d)) T› hModel
  exact @StronglyLocallyContractibleSpace.locallyContractible T ‹TopologicalSpace T› hT
