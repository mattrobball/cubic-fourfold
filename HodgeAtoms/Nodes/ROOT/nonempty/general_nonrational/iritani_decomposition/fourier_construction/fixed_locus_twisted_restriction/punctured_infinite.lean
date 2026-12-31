module
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens
import StacksFrontier.Topology.Dimension.MaximalPointDrop

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A finite puncture of a prestable curve over a field leaves only
infinite connected components. -/
theorem bigJFixed_punctured_infinite {K : Type} [Field K] {D C : Scheme.{0}}
    (π : C ⟶ Spec (.of K)) [PrestableFamily π] (j : D ⟶ C) [IsOpenImmersion j]
    (h : ((Set.range j)ᶜ).Finite) (x : D) : (connectedComponent x).Infinite := by
  let E := irreducibleComponent (j x)
  have he : E ∈ irreducibleComponents C := irreducibleComponent_mem_irreducibleComponents _
  obtain ⟨U,_,hu,_,ue,dis⟩ := Stack.exists_infinite_open_subset_irreducibleComponent π he
    j.isOpenEmbedding.isOpen_range.isClosed_compl h
  have con : _root_.IsPreconnected (j ⁻¹' E) := by
    apply j.isOpenEmbedding.isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_inter_range]
    exact (Stacks.IsPreirreducible.inter_of_isOpen he.1.isPreirreducible
      j.isOpenEmbedding.isOpen_range).isPreconnected
  have sub : j ⁻¹' E ⊆ connectedComponent x :=
    con.subset_connectedComponent (show j x ∈ E from mem_irreducibleComponent)
  intro fin
  apply hu
  apply (fin.image j).subset
  intro z hz
  have hit : z ∈ Set.range j := by
    by_contra hn
    exact Set.disjoint_left.mp dis hz hn
  obtain ⟨t,rfl⟩ := hit
  exact ⟨t,sub (ue hz),rfl⟩

end HodgeAtoms
