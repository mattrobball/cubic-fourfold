module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding.finite_chart_partition
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding.embedding_from_chart_partition

public section

universe u

/-- A compact second-countable finite-dimensional topological manifold embeds in some
finite-dimensional Euclidean space. -/
@[blueprint "topological_manifold_finite_embedding"]
theorem HodgeAtoms.exists_topologicalManifold_embedding
    {d : ℕ} (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] :
    ∃ n : ℕ, ∃ f : T → ULift.{u} (EuclideanSpace ℝ (Fin n)), Topology.IsEmbedding f := by
  obtain ⟨k, charts, weights, hsupport, hcover⟩ :=
    HodgeAtoms.exists_finite_chart_partition (d := d) T
  let supportInChart : ∀ i, Function.support (weights i) ⊆ (charts i).source :=
    fun i => (subset_tsupport (weights i)).trans (hsupport i)
  have nonzeroInChart : ∀ i x, weights i x ≠ 0 → x ∈ (charts i).source := by
    intro i x hx
    exact supportInChart i (Function.mem_support.mpr hx)
  let localEmbeddings (i : Fin k) :
      {x : T // weights i x ≠ 0} → EuclideanSpace ℝ (Fin d) :=
    fun x => charts i x.val
  have hlocalEmbeddings (i : Fin k) : Topology.IsEmbedding (localEmbeddings i) := by
    let incl (x : {x : T // weights i x ≠ 0}) : {x : T // x ∈ (charts i).source} :=
      ⟨x.val, nonzeroInChart i x.val x.property⟩
    have hval : Topology.IsEmbedding
        (Subtype.val : {x : T // x ∈ (charts i).source} → T) :=
      Topology.IsEmbedding.subtypeVal
    have hsub : Topology.IsEmbedding
        (Subtype.val : {x : T // weights i x ≠ 0} → T) :=
      Topology.IsEmbedding.subtypeVal
    have hcomp :
        (Subtype.val : {x : T // x ∈ (charts i).source} → T) ∘ incl =
          (Subtype.val : {x : T // weights i x ≠ 0} → T) := by
      funext x
      rfl
    have hincl : Topology.IsEmbedding incl := by
      apply (hval.of_comp_iff).mp
      rw [hcomp]
      exact hsub
    have hchart : Topology.IsEmbedding
        (fun x : {x : T // x ∈ (charts i).source} => charts i x.val) :=
      (charts i).isEmbedding_restrict
    change Topology.IsEmbedding
      ((fun x : {x : T // x ∈ (charts i).source} => charts i x.val) ∘ incl)
    exact hchart.comp hincl
  exact HodgeAtoms.exists_embedding_of_finite_chart_partition
    (d := fun _ => d) k weights hcover localEmbeddings hlocalEmbeddings
