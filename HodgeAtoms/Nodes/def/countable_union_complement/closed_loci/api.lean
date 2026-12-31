module

public import HodgeAtoms.Nodes.«def».countable_union_complement.closed_loci
import all HodgeAtoms.Nodes.«def».countable_union_complement.closed_loci

public section

namespace HodgeAtoms

universe u v

/-- Extract a countable family of excluded closed sets from a very-general locus. -/
theorem exists_closed_loci {B : Type u} [TopologicalSpace B] {U : Set B}
    (h : «def.countable_union_complement.closed_loci».{u, v} B U) :
    ∃ (I : Type v) (_ : Countable I) (Z : I → Set B),
      (∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ) ∧ U = {b | ∀ i, b ∉ Z i} := h

/-- The complement of a countable family of proper closed sets is a very general locus. -/
theorem closed_loci_of_family {B : Type u} [TopologicalSpace B] {I : Type v} [Countable I]
    (Z : I → Set B) (hZ : ∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ) :
    «def.countable_union_complement.closed_loci».{u, v} B {b | ∀ i, b ∉ Z i} := by
  rw [«def.countable_union_complement.closed_loci».eq_def]
  exact ⟨I, inferInstance, Z, hZ, rfl⟩

end HodgeAtoms
