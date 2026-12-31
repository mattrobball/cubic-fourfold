module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Irreducible
import TauCeti.Topology.NoetherianSpace.Decomposition
public section
namespace HodgeAtoms

/-- Every irreducible component contained in a finite union of irreducible
components is one of them. -/
theorem qrrWeightInclusion {X I J : Type} [TopologicalSpace X] [Fintype J]
    (C : I → Set X) (D : J → Set X) (hc : ∀ i, C i ∈ irreducibleComponents X)
    (hd : ∀ j, D j ∈ irreducibleComponents X) (h : (⋃ i, C i) ⊆ ⋃ j, D j) :
    ∀ i, ∃ j, C i = D j := by
  intro i
  have hmax : Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ ⋃ j, D j) (C i) := by
    refine ⟨⟨(hc i).1, (Set.subset_iUnion C i).trans h⟩, ?_⟩
    intro Z hZ hle
    exact (hc i).2 hZ.1 hle
  obtain ⟨j, hj, -⟩ := (TauCeti.maximal_isIrreducible_subset_iUnion_iff (C := D)
    (fun j => isClosed_of_mem_irreducibleComponents _ (hd j)) (fun j => (hd j).1)).mp hmax
  exact ⟨j, hj⟩
end HodgeAtoms
