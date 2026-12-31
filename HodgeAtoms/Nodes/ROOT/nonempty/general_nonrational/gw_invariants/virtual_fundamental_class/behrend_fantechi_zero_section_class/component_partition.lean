module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc

public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.Topology.Connected.Basic

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Index the clopen connected components by a small finite type. -/
theorem exists_component_conePresentationPartition {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X) :
    ∃ (n : ℕ) (part : ConePresentationPartition X (Fin n))
      (hPiece : ∀ i, IsSeparatedDMFiniteType ((part.piece i).toStackOver X)),
      (∀ i, IsProperMorphismDMStacks (hPiece i) hX ((part.piece i).inclusionOver X)) ∧
      ∀ i, ConnectedSpace (StackPoints ((part.piece i).toStackOver X).X) ∧
        ∃ c, IsStackConnectedComponentInclusion ((part.piece i).inclusionOver X).left c := by
  classical
  have := finite_connectedComponents_of_finiteTypeStack X hX.2.2
  let := Fintype.ofFinite (ConnectedComponents (StackPoints X.X))
  let n := Fintype.card (ConnectedComponents (StackPoints X.X))
  let e : Fin n ≃ ConnectedComponents (StackPoints X.X) := (Fintype.equivFin _).symm
  let Z := fun i => (exists_isStackConnectedComponentInclusion X.X (e i)).choose
  have hinc : ∀ i, IsStackConnectedComponentInclusion ((Z i).inclusionOver X).left (e i) :=
    fun i => (exists_isStackConnectedComponentInclusion X.X (e i)).choose_spec
  have hr (i : Fin n) :
      Set.range (points_map_continuous ((Z i).inclusionOver X).left).choose =
        {x : StackPoints X.X | ConnectedComponents.mk x = e i} := by
    refine Eq.trans (congrArg Set.range ?_) (isStackConnectedComponentInclusion_range_eq (hinc i))
    funext z
    induction z using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      exact (pointsMap_mk ((Z i).inclusionOver X).left S hS x).trans
        (stackPointsMap_mk ((Z i).inclusionOver X).left S hS x).symm
  have hmem (i : Fin n) (x : StackPoints X.X) :
      x ∈ Set.range (points_map_continuous ((Z i).inclusionOver X).left).choose ↔
        ConnectedComponents.mk x = e i :=
    Set.ext_iff.mp (hr i) x
  let part : ConePresentationPartition X (Fin n) :=
    { piece := Z
      isOpen := fun i => isStackConnectedComponentInclusion_open (hinc i)
      disjoint := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro x hi hj
        exact hij (e.injective (((hmem i x).mp hi).symm.trans ((hmem j x).mp hj)))
      covers := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨i, hi⟩ := e.surjective (ConnectedComponents.mk x)
        exact Set.mem_iUnion.mpr ⟨i, (hmem i x).mpr hi.symm⟩ }
  have hPiece : ∀ i, IsSeparatedDMFiniteType ((part.piece i).toStackOver X) :=
    fun i => isSeparatedDMFiniteType_closedSubstack X hX (part.piece i)
  refine ⟨n, part, hPiece, fun i => closedSubstack_inclusionOver_isProper hX (part.piece i)
    (hPiece i), fun i => ⟨?_, e i, hinc i⟩⟩
  have hemb₀ := stackPointsMap_isEmbedding_of_isClosedImmersion _
    (isStackConnectedComponentInclusion_isClosedImmersion (hinc i))
  rw [dmFiniteTypeProperStacks_pointsTopology, dmFiniteTypeProperStacks_pointsTopology] at hemb₀
  have connected_of_range {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B]
      (f : A → B) (hf : Topology.IsEmbedding f) (hc : IsConnected (Set.range f)) :
      ConnectedSpace A := by
    apply connectedSpace_iff_univ.mpr
    apply hf.isInducing.isConnected_image.mp
    rwa [Set.image_univ]
  let f : StackPoints ((Z i).toStackOver X).X → StackPoints X.X :=
    stackPointsMap ((Z i).inclusionOver X).left
  refine connected_of_range (A := StackPoints ((Z i).toStackOver X).X)
    (B := StackPoints X.X) f hemb₀ ?_
  have hrange : Set.range f =
      {y : StackPoints X.X | ConnectedComponents.mk y = e i} :=
    isStackConnectedComponentInclusion_range_eq (hinc i)
  rw [hrange]
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e i)
  have hs : {y : StackPoints X.X | ConnectedComponents.mk y = e i} =
      connectedComponent x := by
    ext y
    change ConnectedComponents.mk y = e i ↔ _
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  rw [hs]
  exact isConnected_connectedComponent

end HodgeAtoms.Stack
