module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.LocalAtTarget
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child1
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child4_inclusion_continuous
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.child4_chart_inclusion_embedding

@[expose] public section

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- The tautological subbundle's total-space inclusion into the product of projective space and
`ℂ^(n+1)` is a topological embedding. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child4"]
theorem tautologicalPrebundleCPn_inclusion_isEmbedding (n : ℕ) :
    let V := tautologicalPrebundleCPn n
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    let incl : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
        TotalSpace (Fin (n + 1) → ℂ)
          (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
      fun x => ⟨x.1, (x.2 : Fin (n + 1) → ℂ)⟩
    Topology.IsEmbedding incl := by
  dsimp only
  let V := tautologicalPrebundleCPn n
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  let f : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) →
      TotalSpace (Fin (n + 1) → ℂ)
        (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) :=
    fun x => ⟨x.proj, (x.snd : Fin (n + 1) → ℂ)⟩
  change IsEmbedding f
  let e (b : Projectivization ℂ (Fin (n + 1) → ℂ)) := V.pretrivializationAt b
  let U : Projectivization ℂ (Fin (n + 1) → ℂ) →
      Opens (TotalSpace (Fin (n + 1) → ℂ)
        (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ))) := fun b =>
    ⟨{y | y.proj ∈ (e b).baseSet}, by
      have hp : Continuous (TotalSpace.proj : TotalSpace (Fin (n + 1) → ℂ)
          (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)) →
          Projectivization ℂ (Fin (n + 1) → ℂ)) :=
        FiberBundle.continuous_proj (F := Fin (n + 1) → ℂ)
          (E := Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ))
      exact hp.isOpen_preimage _ (e b).open_baseSet⟩
  let C : Projectivization ℂ (Fin (n + 1) → ℂ) → Type := fun b => (e b).target
  let iV : ∀ b, C b → TotalSpace ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) :=
    fun b z => (e b).toPartialEquiv.symm z.1
  have hU : Set.range f ⊆ ((iSup U : Opens (TotalSpace (Fin (n + 1) → ℂ)
      (Trivial (Projectivization ℂ (Fin (n + 1) → ℂ)) (Fin (n + 1) → ℂ)))) : Set _) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact (le_iSup U x.proj) (by
      change f x ∈ (U x.proj : Set _)
      simpa [U, f] using V.mem_base_pretrivializationAt x.proj)
  refine _root_.isEmbedding_of_iSup_eq_top_of_preimage_subset_range f
    (by exact tautologicalPrebundleCPn_inclusion_continuous n) U hU C iV ?_ ?_ ?_
  · intro b
    change Continuous (fun z : (e b).target => (e b).toPartialEquiv.symm z.1)
    exact continuousOn_iff_continuous_domRestrict.mp
      (V.toFiberPrebundle.continuous_symm_of_mem_pretrivializationAtlas
        (V.pretrivialization_mem_atlas b))
  · intro b x hx
    have hbase : x.proj ∈ (e b).baseSet := by
      simpa [U, f] using hx
    have hsource : x ∈ (e b).source := by
      rw [(e b).source_eq]
      exact hbase
    let z : C b := ⟨(e b) x, (e b).map_source' hsource⟩
    refine ⟨z, ?_⟩
    change (e b).toPartialEquiv.symm ((e b) x) = x
    exact (e b).left_inv' hsource
  · intro b
    change IsEmbedding (fun z : (e b).target =>
      f ((e b).toPartialEquiv.symm z.1))
    simpa [f] using tautologicalPrebundleCPn_chart_inclusion_isEmbedding n b

end HodgeAtoms.TautologicalLineBundleCPn
