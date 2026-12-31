module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.Topology.Irreducible

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A nonempty open subspace of an irreducible point space is dense and irreducible. -/
@[blueprint "points_open_embedding_dense_irreducible"]
theorem pointsOpenEmbedding_dense_irreducible {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    (f : U → Points F) (hf : Topology.IsOpenEmbedding f)
    (hF : IsIrreducible (Set.univ : Set (Points F))) (hU : Nonempty U) :
    Dense (Set.range f) ∧ IsIrreducible (Set.univ : Set U) := by
  have hNonemptyF : Nonempty (Points F) := by
    rcases hF.nonempty with ⟨x, _⟩
    exact ⟨x⟩
  letI : IrreducibleSpace (Points F) := {
    toPreirreducibleSpace := ⟨hF.isPreirreducible⟩
    toNonempty := hNonemptyF
  }
  have hRange : (Set.range f).Nonempty := by
    rcases hU with ⟨u⟩
    exact ⟨f u, Set.mem_range_self u⟩
  have hDense : Dense (Set.range f) := hf.isOpen_range.dense hRange
  letI : Nonempty U := hU
  letI : IrreducibleSpace U := hf.irreducibleSpace
  exact ⟨hDense, IrreducibleSpace.isIrreducible_univ U⟩

end HodgeAtoms.Stack
