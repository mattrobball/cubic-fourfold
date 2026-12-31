module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_euclidean_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.compact_euclidean_enr_finite_simplicial_retract

public section

universe u

/-- Every compact Hausdorff second-countable topological manifold of finite
dimension is a retract of the realization of some finite geometric simplicial
complex in a lifted finite-dimensional Euclidean space (in the same universe). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.finite_simplicial_retract"]
theorem HodgeAtoms.exists_finiteSimplicialRetract_topological
    {d : ℕ} (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] :
    ∃ n : ℕ, ∃ K : Geometry.SimplicialComplex ℝ (ULift.{u} (EuclideanSpace ℝ (Fin n))),
      K.faces.Finite ∧
        ∃ i : T → K.space, Continuous i ∧
          ∃ r : K.space → T, Continuous r ∧ r ∘ i = id := by
  obtain ⟨n, A, hA, hHomeo, hLC⟩ :=
    HodgeAtoms.exists_compactEuclideanModel_topologicalManifold (d := d) T
  obtain ⟨m, K, hK, i, hi, r, hr, hri⟩ :=
    HodgeAtoms.exists_finiteSimplicialRetract_compactLocallyContractible A hA hLC
  refine ⟨m, K, hK, i ∘ hHomeo.some, hi.comp hHomeo.some.continuous,
    hHomeo.some.symm ∘ r, hHomeo.some.symm.continuous.comp hr, ?_⟩
  funext x
  change hHomeo.some.symm (r (i (hHomeo.some x))) = x
  have h := congrFun hri (hHomeo.some x)
  change r (i (hHomeo.some x)) = hHomeo.some x at h
  rw [h]
  exact hHomeo.some.symm_apply_apply x
