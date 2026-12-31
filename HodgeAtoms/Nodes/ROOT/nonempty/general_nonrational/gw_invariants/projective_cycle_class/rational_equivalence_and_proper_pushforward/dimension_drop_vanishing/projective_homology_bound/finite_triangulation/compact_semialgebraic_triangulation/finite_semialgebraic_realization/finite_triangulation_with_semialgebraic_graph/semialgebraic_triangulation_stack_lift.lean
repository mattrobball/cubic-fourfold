module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_triangulation_closure_pieces

@[expose] public section

open Set Topology

namespace HodgeAtoms

/-- Lift a compatible finite semialgebraic triangulation of a compact set's base projection
across a boundary-matching semialgebraic CAD stack when every stack cell is contained in
or disjoint from each transformed target set. -/
@[blueprint "semialgebraic_triangulation_stack_lift"]
theorem semialgebraic_triangulation_stack_lift {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hA : IsCompact A)
    (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (𝒟 : Set (Set (Fin n → ℝ))) (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hadapted : ∀ C ∈ 𝒟, ∀ E ∈ TauCeti.stackCells C (θ C), ∀ B ∈ insert A 𝒜,
      E ⊆ u '' (WithLp.toLp 2 ⁻¹' B) ∨ Disjoint E (u '' (WithLp.toLp 2 ⁻¹' B)))
    (hbase : HasCompatibleSemialgebraicTriangulation
      (WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A))))
      ((fun C : Set (Fin n → ℝ) => WithLp.toLp 2 '' C) '' 𝒟)) :
    HasCompatibleSemialgebraicTriangulation A 𝒜 := by
  classical
  have hfin : 𝒟.Finite := hstack.base_cad.finite
  haveI : Fintype ↥𝒟 := hfin.fintype
  let pieces : ↥𝒟 → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun D =>
    A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹' (⋃₀ TauCeti.stackCells D.val (θ D.val))
  have hcover : A = ⋃ i, pieces i := by
    apply Set.Subset.antisymm
    · intro a ha
      let x := u (WithLp.ofLp a)
      have hxmem : x ∈ ⋃₀ (⋃ D ∈ 𝒟, TauCeti.stackCells D (θ D)) := by
        rw [TauCeti.sUnion_biUnion_stackCells (fun C hC x => ((hstack.stack C hC).strictMono x).monotone)]
        obtain ⟨D, ⟨hD, hxD⟩, -⟩ := (hstack.base_cad.isPartition.2 (Fin.tail x))
        exact Set.preimage_mono (Set.subset_sUnion_of_mem hD) hxD
      rcases Set.mem_sUnion.1 hxmem with ⟨E, hE, hxE⟩
      rcases Set.mem_iUnion.1 hE with ⟨D, hE⟩
      rcases Set.mem_iUnion.1 hE with ⟨hD, hE⟩
      refine Set.mem_iUnion.2 ⟨⟨D, hD⟩, ?_⟩
      exact ⟨ha, Set.mem_sUnion.2 ⟨E, hE, hxE⟩⟩
    · intro a ha
      rcases Set.mem_iUnion.1 ha with ⟨i, h⟩
      exact h.1
  have hdisj : Pairwise (Function.onFun Disjoint pieces) := by
    intro i j hij
    have hbasepd : 𝒟.PairwiseDisjoint id := by
      intro C hC C' hC' hCC
      show Disjoint C C'
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨D, ⟨hD, hxD⟩, huniq⟩ := hstack.base_cad.isPartition.2 x
      exact hCC ((huniq C ⟨hC, hx⟩).trans (huniq C' ⟨hC', hx'⟩).symm)
    have hbig := TauCeti.pairwiseDisjoint_biUnion_stackCells hbasepd
      (fun C hC x => ((hstack.stack C hC).strictMono x).injective)
    show Disjoint (pieces i) (pieces j)
    rw [Set.disjoint_left]
    intro y hy hy'
    let x := u (WithLp.ofLp y)
    have hx : x ∈ ⋃₀ TauCeti.stackCells i.val (θ i.val) := hy.2
    have hx' : x ∈ ⋃₀ TauCeti.stackCells j.val (θ j.val) := hy'.2
    rw [Set.mem_sUnion] at hx hx'
    obtain ⟨E, hE, hxE⟩ := hx
    obtain ⟨E', hE', hxE'⟩ := hx'
    have hEE : E = E' := by
      by_contra hne
      exact (Set.disjoint_left.1 (hbig
        (Set.mem_iUnion.2 ⟨i.val, Set.mem_iUnion.2 ⟨i.property, hE⟩⟩)
        (Set.mem_iUnion.2 ⟨j.val, Set.mem_iUnion.2 ⟨j.property, hE'⟩⟩) hne) hxE) hxE'
    subst hEE
    have hi : Fin.tail x ∈ i.val := TauCeti.tail_mem_of_mem_stackCells hE hxE
    have hj : Fin.tail x ∈ j.val := TauCeti.tail_mem_of_mem_stackCells hE' hxE'
    exact (Set.disjoint_left.1 (hbasepd i.property j.property (fun h => hij (Subtype.ext h)))) hi hj
  have hpiece : Nonempty (MatchingClosureTriangulations pieces 𝒜) :=
    stack_lift_single_cell A 𝒜 hA u 𝒟 k θ hstack hadapted hbase
  have hUnion : A = ⋃ i, closure (pieces i) := by
    apply Set.Subset.antisymm
    · intro a ha
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ▸ ha)
      exact Set.mem_iUnion.2 ⟨i, subset_closure hi⟩
    · apply Set.iUnion_subset
      intro i
      apply closure_minimal _ hA.isClosed
      intro a ha
      exact ha.1
  exact compatible_triangulation_closure_pieces A pieces 𝒜 hA hcover hdisj hUnion hpiece

end HodgeAtoms
