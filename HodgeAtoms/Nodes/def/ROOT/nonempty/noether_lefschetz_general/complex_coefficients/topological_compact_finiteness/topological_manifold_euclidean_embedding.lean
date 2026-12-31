module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.LocallyContractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_locally_contractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.homeomorph_locally_contractible

public section

universe u

/-- A compact topological manifold is homeomorphic to a compact locally contractible
subset of a finite-dimensional Euclidean space. -/
@[blueprint "topological_manifold_euclidean_embedding"]
theorem HodgeAtoms.exists_compactEuclideanModel_topologicalManifold
    {d : ℕ} (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] :
    ∃ n : ℕ, ∃ A : Set (ULift.{u} (EuclideanSpace ℝ (Fin n))),
      IsCompact A ∧ Nonempty (T ≃ₜ A) ∧ LocallyContractibleSpace A := by
  obtain ⟨n, f, hf⟩ := HodgeAtoms.exists_topologicalManifold_embedding (d := d) T
  let A : Set (ULift.{u} (EuclideanSpace ℝ (Fin n))) := Set.range f
  let e : T ≃ₜ A := hf.toHomeomorph
  have hA : IsCompact A := isCompact_range hf.continuous
  have hT : LocallyContractibleSpace T :=
    HodgeAtoms.topologicalManifold_locallyContractible (d := d) T
  have hLC : LocallyContractibleSpace A := HodgeAtoms.Homeomorph.locallyContractibleSpace e hT
  exact ⟨n, A, hA, ⟨e⟩, hLC⟩
