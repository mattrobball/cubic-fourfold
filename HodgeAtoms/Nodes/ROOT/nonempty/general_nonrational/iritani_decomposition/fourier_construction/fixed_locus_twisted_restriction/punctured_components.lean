module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_inter_connected_union
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.incidence_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import StacksFrontier.Topology.Dimension.MaximalPointDrop
import TauCeti.AlgebraicGeometry.Noetherian

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Each component left by puncturing a connected Noetherian space meets
an irreducible component through the deleted closed point. -/
theorem bigJFixed_punctured_cover {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (fin : (irreducibleComponents X).Finite) {z : X} (hz : IsClosed ({z} : Set X))
    (x : X) (hx : x ≠ z) :
    ∃ E ∈ irreducibleComponents X, z ∈ E ∧
      (E ∩ connectedComponentIn ({z}ᶜ : Set X) x).Nonempty := by
  let P := ({z}ᶜ : Set X)
  let K := connectedComponentIn P x
  let A := {E ∈ irreducibleComponents X | (E ∩ K).Nonempty}
  let B := irreducibleComponents X \ A
  have ca : IsClosed (⋃₀ A) := (fin.subset (show A ⊆ _ from fun _ h => h.1)).isClosed_sUnion
    fun E h => isClosed_of_mem_irreducibleComponents E h.1
  have cb : IsClosed (⋃₀ B) := (fin.subset (Set.sdiff_subset : B ⊆ _)).isClosed_sUnion
    fun E h => isClosed_of_mem_irreducibleComponents E h.1
  have cov : Set.univ ⊆ (⋃₀ A) ∪ (⋃₀ B) := by
    intro y _
    by_cases e : irreducibleComponent y ∈ A
    · exact .inl (Set.mem_sUnion.mpr ⟨_, e, mem_irreducibleComponent⟩)
    · exact .inr (Set.mem_sUnion.mpr ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents y, e⟩,
        mem_irreducibleComponent⟩)
  suffices z ∈ ⋃₀ A by
    obtain ⟨E, hE, he⟩ := Set.mem_sUnion.mp this
    exact ⟨E, hE.1, he, hE.2⟩
  by_contra h
  have ax : x ∈ ⋃₀ A := Set.mem_sUnion.mpr ⟨irreducibleComponent x,
    ⟨irreducibleComponent_mem_irreducibleComponents x, x, mem_irreducibleComponent,
      mem_connectedComponentIn (show x ∈ P from hx)⟩, mem_irreducibleComponent⟩
  obtain ⟨y, _, ya, yb⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ ca cb cov
    ⟨x, Set.mem_univ _, ax⟩ ⟨z, Set.mem_univ _, (cov (Set.mem_univ z)).resolve_left h⟩
  have yp : y ∈ P := fun e => h ((show y = z from e) ▸ ya)
  obtain ⟨E, hE, hy⟩ := Set.mem_sUnion.mp ya
  obtain ⟨F, hF, hy'⟩ := Set.mem_sUnion.mp yb
  obtain ⟨u, hu, uk⟩ := hE.2
  have pc := (Stacks.IsPreirreducible.inter_of_isOpen hE.1.1.2 hz.isOpen_compl).isPreconnected
  have yk := pc.subset_connectedComponentIn ⟨hu, connectedComponentIn_subset _ _ uk⟩
    Set.inter_subset_right (show y ∈ E ∩ P from ⟨hy, yp⟩)
  rw [← connectedComponentIn_eq uk] at yk
  exact hF.2 ⟨hF.1, y, hy', yk⟩

/-- Distinct components meeting in a genus-zero curve are separated by
deleting their intersection point. -/
theorem bigJFixed_node_separates {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (hg : GenusZero C.toBase)
    {E F : Set C.total} (hE : E ∈ irreducibleComponents C.total)
    (hF : F ∈ irreducibleComponents C.total) (ne : E ≠ F)
    {z x y : C.total} (ez : z ∈ E) (fz : z ∈ F) (ex : x ∈ E) (fy : y ∈ F) :
    y ∉ connectedComponentIn ({z}ᶜ : Set C.total) x := by
  have : IsNoetherian C.total := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.toBase
  have fin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := C.total)
  let M := irreducibleComponents C.total \ {E}
  let A := connectedComponentIn (⋃₀ M) z
  let L := {D ∈ M | D ⊆ A}
  let N := irreducibleComponents C.total \ L
  have sm (D) (hd : D ∈ M) (u) (hu : u ∈ D) (ha : u ∈ A) : D ⊆ A := by
    have sub := hd.1.1.isConnected.isPreconnected.subset_connectedComponentIn hu
      (Set.subset_sUnion_of_mem hd)
    rw [← connectedComponentIn_eq ha] at sub
    exact sub
  have zA : z ∈ A := mem_connectedComponentIn (Set.mem_sUnion.mpr ⟨F, ⟨hF, Ne.symm ne⟩, fz⟩)
  have eA : A = ⋃₀ L := by
    refine Set.Subset.antisymm ?_ (Set.sUnion_subset fun D hd => hd.2)
    intro u hu
    obtain ⟨D, hd, ud⟩ := Set.mem_sUnion.mp (connectedComponentIn_subset _ _ hu)
    exact Set.mem_sUnion.mpr ⟨D, ⟨hd, sm D hd u ud hu⟩, ud⟩
  have ca : IsClosed A := by
    rw [eA]
    exact (fin.subset (show L ⊆ _ from fun _ h => h.1.1)).isClosed_sUnion fun D h =>
      isClosed_of_mem_irreducibleComponents D h.1.1
  have cn : IsClosed (⋃₀ N) := (fin.subset (Set.sdiff_subset : N ⊆ _)).isClosed_sUnion
    fun D h => isClosed_of_mem_irreducibleComponents D h.1
  have sub : (E ∩ A).Subsingleton := by
    have dim : topologicalKrullDim C.total ≤ 1 := by
      exact_mod_cast (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1)
        C.toBase).mp inferInstance
    have pc : _root_.IsPreconnected A := isPreconnected_connectedComponentIn
    have non : A.Nonempty := ⟨z, zA⟩
    rw [eA] at pc ca non ⊢
    exact subsingleton_inter_sUnion_irreducibleComponents_of_isPreconnected C.toBase dim
      (A0 C.toBase hg) hE (fun _ h => h.1.1) (fun h => h.1.2 rfl) pc non ca
  intro hy
  have cov : connectedComponentIn ({z}ᶜ : Set C.total) x ⊆ A ∪ ⋃₀ N := by
    intro u _
    by_cases h : irreducibleComponent u ∈ L
    · exact .inl (h.2 mem_irreducibleComponent)
    · exact .inr (Set.mem_sUnion.mpr ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents u, h⟩,
        mem_irreducibleComponent⟩)
  have hx := connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩
  have xe : x ∈ ⋃₀ N := Set.mem_sUnion.mpr ⟨E, ⟨hE, fun h => h.1.2 rfl⟩, ex⟩
  obtain ⟨u, hu, ua, un⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ ca cn cov ⟨y, hy, sm F ⟨hF, Ne.symm ne⟩ z fz zA fy⟩ ⟨x, mem_connectedComponentIn hx, xe⟩
  obtain ⟨D, hd, ud⟩ := Set.mem_sUnion.mp un
  by_cases he : D = E
  · subst D
    exact connectedComponentIn_subset _ _ hu (sub ⟨ud, ua⟩ ⟨ez, zA⟩)
  exact hd.2 ⟨⟨hd.1, he⟩, sm D ⟨hd.1, he⟩ u ud ua⟩

/-- Removing a node of a geometric genus-zero fibre gives precisely two
components. Points on the two incident components represent the two sides. -/
theorem bigJFixed_punctured_components {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (hg : GenusZero C.toBase)
    {z : C.total} (hz : z ∉ C.toBase.smoothLocus) :
    ∃ x y : C.total, x ≠ z ∧ y ≠ z ∧
      y ∉ connectedComponentIn ({z}ᶜ : Set C.total) x ∧
      ∀ t : C.total, t ≠ z → t ∈ connectedComponentIn ({z}ᶜ : Set C.total) x ∨
        t ∈ connectedComponentIn ({z}ᶜ : Set C.total) y := by
  let E := irreducibleComponent z
  have hE : E ∈ irreducibleComponents C.total := irreducibleComponent_mem_irreducibleComponents z
  have ez : z ∈ E := mem_irreducibleComponent
  obtain ⟨F, hF, ne, fz⟩ := A2_exists_other_irreducibleComponent hg hE ez hz
  have : IsNoetherian C.total := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.toBase
  have : ConnectedSpace C.total :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := C.toBase)
  have fin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := C.total)
  have cz : IsClosed ({z} : Set C.total) := by
    have eq : E ∩ F = {z} := Set.Subsingleton.eq_singleton_of_mem
      (A1_inter_irreducibleComponents_subsingleton hg hE hF ne.symm) ⟨ez, fz⟩
    rw [← eq]
    exact (isClosed_of_mem_irreducibleComponents _ hE).inter
      (isClosed_of_mem_irreducibleComponents _ hF)
  let L := {D ∈ irreducibleComponents C.total | z ∈ D}
  have pair : ({E,F} : Set (Set C.total)) = L := by
    apply Set.eq_of_subset_of_ncard_le
    · exact Set.insert_subset ⟨hE, ez⟩ (Set.singleton_subset_iff.mpr ⟨hF, fz⟩)
    · rw [Set.ncard_pair ne.symm, ← Nat.card_coe_set_eq]
      exact (card_irreducibleComponents_through_le K (X := C.total) (x := z)).1
    · exact fin.subset fun _ h => h.1
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ E ⊆ F from
    fun h => ne (Set.Subset.antisymm (hE.2 hF.1 h) h))
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp (show ¬ F ⊆ E from
    fun h => ne (Set.Subset.antisymm h (hF.2 hE.1 h)))
  have nx : x ≠ z := fun e => hx' (e.symm ▸ fz)
  have ny : y ≠ z := fun e => hy' (e.symm ▸ ez)
  refine ⟨x,y,nx,ny,bigJFixed_node_separates C hg hE hF ne.symm ez fz hx hy, ?_⟩
  intro t ht
  obtain ⟨D, hd, zd, u, ud, hu⟩ := bigJFixed_punctured_cover fin cz t ht
  have mem : D ∈ ({E,F} : Set (Set C.total)) := pair.symm ▸ (show D ∈ L from ⟨hd, zd⟩)
  have pc := (Stacks.IsPreirreducible.inter_of_isOpen hd.1.2 cz.isOpen_compl).isPreconnected
  have sub : D ∩ ({z}ᶜ : Set C.total) ⊆ connectedComponentIn ({z}ᶜ : Set C.total) t := by
    rw [connectedComponentIn_eq hu]
    exact pc.subset_connectedComponentIn ⟨ud, connectedComponentIn_subset _ _ hu⟩ Set.inter_subset_right
  have ht' := mem_connectedComponentIn (show t ∈ ({z}ᶜ : Set C.total) from ht)
  rcases Set.mem_insert_iff.mp mem with e | e
  · left
    rw [← connectedComponentIn_eq (sub (show x ∈ _ from ⟨e.symm ▸ hx, nx⟩))]
    exact ht'
  · have eq : D = F := e
    right
    rw [← connectedComponentIn_eq (sub (show y ∈ _ from ⟨eq.symm ▸ hy, ny⟩))]
    exact ht'

end HodgeAtoms
