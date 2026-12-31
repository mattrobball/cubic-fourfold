module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut

@[expose] public section

/-- A multigraph is a tree when it is connected on its vertices and every edge is a bridge.
For a multigraph this characterization includes the edge cases: a loop is not a bridge, and
two parallel edges cannot both be bridges. Thus the condition rules out loops and repeated
edges while retaining the actual edge type. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child1"]
def incidenceGraphIsTree {V E : Type*} (G : Graph V E) : Prop :=
  (∀ v w, v ∈ G.vertexSet → w ∈ G.vertexSet →
    Relation.ReflTransGen G.Adj v w) ∧
  (∀ e, e ∈ G.edgeSet → Graph.IsBridge G e)
