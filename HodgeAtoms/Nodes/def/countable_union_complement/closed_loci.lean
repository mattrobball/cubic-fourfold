module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Basic
public import Mathlib.Data.Countable.Defs

@[expose] public section

@[blueprint "def.countable_union_complement.closed_loci"]
def «def.countable_union_complement.closed_loci»
    (B : Type*) [TopologicalSpace B] (U : Set B) : Prop :=
  ∃ (I : Type*) (_ : Countable I) (Z : I → Set B),
    (∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ) ∧
      U = {b | ∀ i, b ∉ Z i}
