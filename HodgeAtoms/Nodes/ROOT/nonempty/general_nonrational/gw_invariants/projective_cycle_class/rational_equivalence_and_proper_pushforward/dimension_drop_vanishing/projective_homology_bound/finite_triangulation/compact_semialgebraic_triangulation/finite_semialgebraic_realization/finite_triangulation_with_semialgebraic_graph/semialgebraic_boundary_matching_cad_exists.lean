module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Geometry.RealAlgebraic.Stack.Frontier.Lifting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.semialgebraic_ordered_heights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.semialgebraic_compress_heights

public section

open Set Topology

namespace HodgeAtoms

/-- A finite semialgebraic family admits adapted coordinates and a boundary-matching CAD stack. -/
@[blueprint "semialgebraic_boundary_matching_cad_exists"]
theorem exists_semialgebraic_boundary_matching_cad_exists {n : ℕ}
    (𝓕 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h𝓕 : 𝓕.Finite)
    (hsa : ∀ B ∈ 𝓕, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B)) :
    ∃ (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (𝒟 : Set (Set (Fin n → ℝ))) (k : Set (Fin n → ℝ) → ℕ)
      (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ),
      BoundaryMatchingSemialgebraicStacks 𝒟 k θ ∧
      (∀ C ∈ 𝒟, ∀ E ∈ TauCeti.stackCells C (θ C), ∀ B ∈ 𝓕,
        E ⊆ u '' (WithLp.toLp 2 ⁻¹' B) ∨ Disjoint E (u '' (WithLp.toLp 2 ⁻¹' B))) := by
  induction n with
  | zero =>
    obtain ⟨u, m, h, hc, hg, ho, hs⟩ := exists_semialgebraic_ordered_heights 𝓕 h𝓕 hsa
    obtain ⟨𝓖, _, _, lift⟩ :=
      exists_boundary_matching_stacks_of_ordered_heights 𝓕 h𝓕 hsa u m h hc hg ho hs
    let v := LinearEquiv.refl ℝ (Fin 0 → ℝ)
    have front : ∀ C ∈ ({univ} : Set (Set (Fin 0 → ℝ))), ∀ B ∈ ({univ} : Set (Set (Fin 0 → ℝ))),
        (B ∩ closure C).Nonempty → B ⊆ closure C := by
      simp
    have adapted : ∀ C ∈ ({univ} : Set (Set (Fin 0 → ℝ))), ∀ A ∈ 𝓖,
        C ⊆ v '' (WithLp.toLp 2 ⁻¹' A) ∨ Disjoint C (v '' (WithLp.toLp 2 ⁻¹' A)) := by
      intro C _ A _
      by_cases hdis : Disjoint C (v '' (WithLp.toLp 2 ⁻¹' A))
      · exact Or.inr hdis
      obtain ⟨x, _, hx⟩ := Set.not_disjoint_iff.mp hdis
      exact Or.inl fun y _ => Subsingleton.elim x y ▸ hx
    obtain ⟨w, k, θ, _, hstack, hcompat⟩ :=
      lift v {univ} TauCeti.IsCAD.zero front adapted
    exact ⟨u.trans w, {univ}, k, θ, hstack, hcompat⟩
  | succ n ih =>
    obtain ⟨u, m, h, hc, hg, ho, hs⟩ := exists_semialgebraic_ordered_heights 𝓕 h𝓕 hsa
    obtain ⟨𝓖, h𝓖, hsa𝓖, lift⟩ :=
      exists_boundary_matching_stacks_of_ordered_heights 𝓕 h𝓕 hsa u m h hc hg ho hs
    obtain ⟨v, 𝒞, k, θ, hstack, hadapt⟩ := ih 𝓖 h𝓖 hsa𝓖
    let 𝒟 := ⋃ C ∈ 𝒞, TauCeti.stackCells C (θ C)
    have hcad : TauCeti.IsCAD (n + 1) 𝒟 :=
      TauCeti.IsCAD.succ k θ hstack.base_cad hstack.stack
    have front : ∀ C ∈ 𝒟, ∀ B ∈ 𝒟, (B ∩ closure C).Nonempty → B ⊆ closure C := by
      intro C hC B hB hne
      refine TauCeti.subset_closure_of_mem_biUnion_stackCells (ℬ := 𝒞) (θ := θ)
        (fun D hD E hE => hstack.frontier E hE D hD)
        (fun D hD => (hstack.stack D hD).continuous)
        (fun D hD => (hstack.stack D hD).strictMono) ?_ hB hC hne
      intro D hD E hE hDE _
      obtain ⟨σ, _, hlim⟩ := hstack.limits E hE D hD hDE
      exact ⟨σ, hlim⟩
    have adapted : ∀ C ∈ 𝒟, ∀ A ∈ 𝓖,
        C ⊆ v '' (WithLp.toLp 2 ⁻¹' A) ∨ Disjoint C (v '' (WithLp.toLp 2 ⁻¹' A)) := by
      intro C hC
      obtain ⟨D, hD, hDC⟩ := Set.mem_iUnion₂.mp hC
      exact hadapt D hD C hDC
    obtain ⟨w, k', θ', _, hstack', hcompat⟩ := lift v 𝒟 hcad front adapted
    exact ⟨u.trans w, 𝒟, k', θ', hstack', hcompat⟩

end HodgeAtoms
