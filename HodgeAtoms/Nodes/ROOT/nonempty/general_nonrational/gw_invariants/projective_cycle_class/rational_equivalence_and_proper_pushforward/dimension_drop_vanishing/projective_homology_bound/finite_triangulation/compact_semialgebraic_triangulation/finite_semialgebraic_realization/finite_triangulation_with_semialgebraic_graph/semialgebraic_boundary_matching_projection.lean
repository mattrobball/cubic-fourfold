module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.semialgebraic_boundary_matching_cad_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compact_semialgebraic_linear_projection
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open Set Topology

namespace HodgeAtoms

/-- A compact semialgebraic set and a finite family of semialgebraic sets admit linear
coordinates in which a CAD of the base has semialgebraic stacks with surjective frontier
matching. Each lifted stack cell is contained in or disjoint from every transformed set, and
the base projection of the transformed compact set is compact and semialgebraic. -/
@[blueprint "semialgebraic_boundary_matching_projection"]
theorem exists_semialgebraic_boundary_matching_projection {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hA : IsCompact A)
    (h𝒜 : 𝒜.Finite)
    (hsa : ∀ B ∈ insert A 𝒜, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B)) :
    ∃ (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (𝒟 : Set (Set (Fin n → ℝ))) (k : Set (Fin n → ℝ) → ℕ)
      (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ),
      BoundaryMatchingSemialgebraicStacks 𝒟 k θ ∧
      (∀ C ∈ 𝒟, ∀ E ∈ TauCeti.stackCells C (θ C), ∀ B ∈ insert A 𝒜,
        E ⊆ u '' (WithLp.toLp 2 ⁻¹' B) ∨ Disjoint E (u '' (WithLp.toLp 2 ⁻¹' B))) ∧
      let P : Set (EuclideanSpace ℝ (Fin n)) :=
        WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)))
      IsCompact P ∧ TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' P) := by
  classical
  have h𝓕 : (insert A 𝒜).Finite := Finite.insert A h𝒜
  have hCAD := exists_semialgebraic_boundary_matching_cad_exists
    (insert A 𝒜) h𝓕 hsa
  rcases hCAD with ⟨u, 𝒟, k, θ, hmatching, hadapted⟩
  have hAsemi : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A) :=
    hsa A (by simp)
  have hprojection := compact_semialgebraic_linear_projection A hA hAsemi u
  exact ⟨u, 𝒟, k, θ, hmatching, hadapted, hprojection⟩

end HodgeAtoms
