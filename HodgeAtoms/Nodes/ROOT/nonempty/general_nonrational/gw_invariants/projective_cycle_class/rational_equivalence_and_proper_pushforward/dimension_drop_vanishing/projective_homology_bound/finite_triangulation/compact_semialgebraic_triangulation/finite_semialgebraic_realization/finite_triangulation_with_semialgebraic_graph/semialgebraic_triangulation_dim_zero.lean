module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation

@[expose] public section

open Set Topology

namespace HodgeAtoms

@[blueprint "semialgebraic_triangulation_dim_zero"]
theorem semialgebraic_triangulation_dim_zero
    (A : Set (EuclideanSpace ℝ (Fin 0))) (𝒜 : Set (Set (EuclideanSpace ℝ (Fin 0)))) :
    HasCompatibleSemialgebraicTriangulation A 𝒜 := by
  classical
  let E := EuclideanSpace ℝ (Fin 0)
  haveI : Subsingleton E := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  have hull_eq (s : Finset E) : convexHull ℝ (s : Set E) = s :=
    (Set.subsingleton_of_subsingleton (s := (s : Set E))).convex.convexHull_eq
  let K : Geometry.SimplicialComplex ℝ E :=
    .ofErase {s | (s : Set E) ⊆ A}
      (fun _ _ => affineIndependent_of_subsingleton ℝ _)
      (fun _ _ hst ht => Set.Subset.trans (Finset.coe_subset.mpr hst) ht)
      (fun s _ t _ => by
        rw [hull_eq s, hull_eq t]
        exact subset_convexHull ℝ _)
  have hKA : K.space = A := by
    ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      rw [hull_eq] at hx
      exact hs.1 hx
    · intro hx
      refine ⟨{x}, ⟨?_, by simp⟩, ?_⟩
      · simpa using hx
      · rw [hull_eq]
        simp
  let e := Homeomorph.setCongr hKA
  refine ⟨0, K, Set.toFinite _, e, ?_, ?_⟩
  · apply Set.Finite.isSemialgebraic
    exact (Set.finite_range _).preimage (PiLp.homeomorph 2 _).symm.injective.injOn
  · intro B _ s _
    dsimp only
    by_cases h : (A ∩ B).Nonempty
    · obtain ⟨a, _, haB⟩ := h
      exact Or.inl (fun x _ => Subsingleton.elim a x ▸ haB)
    · refine Or.inr (Set.disjoint_left.2 ?_)
      rintro _ ⟨x, _, rfl⟩ hxB
      exact h ⟨_, (e x).property, hxB⟩

end HodgeAtoms
