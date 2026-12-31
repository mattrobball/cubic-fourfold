module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

@[expose] public section

namespace HodgeAtoms

@[blueprint "genus_zero_node_edges_cardinality_bridges"]
theorem genusZeroNodeEdgesCardinalityBridges
    {V E : Type*} (G : Graph V E) [Finite G.vertexSet] [Finite G.edgeSet]
    (hconn : ∀ v ∈ G.vertexSet, ∀ w ∈ G.vertexSet, Relation.ReflTransGen G.Adj v w)
    (hcard : Nat.card G.edgeSet + 1 = Nat.card G.vertexSet) :
    ∀ e ∈ G.edgeSet, G.IsBridge e := by
  classical
  have hpos : 0 < Nat.card G.vertexSet := by
    rw [← hcard]
    omega
  have hvertex : G.vertexSet.Nonempty := by
    rcases (Nat.card_pos_iff.mp hpos).1 with ⟨v⟩
    exact ⟨v.1, v.2⟩
  have hGconn : G.Connected :=
    (Graph.connected_iff_forall_reachable).2 ⟨hvertex, by
      intro x y hx hy
      induction hconn x hx y hy with
      | refl => exact Graph.Reachable.refl hx
      | tail hab hbc ih =>
          obtain ⟨e, he⟩ := hbc
          exact (ih he.left_mem).trans he.reachable⟩
  have hHconn : G.toSimpleGraph.Connected :=
    (Graph.connected_iff_toSimpleGraph_connected).mp hGconn
  letI : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite _
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  let linkWitness (p : G.toSimpleGraph.edgeSet) :
      {e : E // G.IsLink e p.val.out.1 p.val.out.2} := by
    have hadj : G.toSimpleGraph.Adj p.val.out.1 p.val.out.2 := by
      rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
      exact p.property
    change _ ∧ G.Adj p.val.out.1 p.val.out.2 at hadj
    exact ⟨Classical.choose hadj.2, Classical.choose_spec hadj.2⟩
  let pick (p : G.toSimpleGraph.edgeSet) : G.edgeSet :=
    ⟨(linkWitness p).val, (linkWitness p).property.edge_mem⟩
  have hpick_link (p : G.toSimpleGraph.edgeSet) :
      G.IsLink (pick p) p.val.out.1 p.val.out.2 := (linkWitness p).property
  have hpick_ends (p : G.toSimpleGraph.edgeSet) :
      G.edgeEnds (pick p) = s(p.val.out.1, p.val.out.2) :=
    (G.edgeEnds_eq_iff_isLink (pick p) _ _).2 (hpick_link p)
  have hpick_inj : Function.Injective pick := by
    intro p q hpq
    apply Subtype.ext
    have hEnds : G.edgeEnds (pick p) = G.edgeEnds (pick q) := congrArg G.edgeEnds hpq
    calc
      p.val = s(p.val.out.1, p.val.out.2) := (Sym2.mk_fst_out_snd_out p.val).symm
      _ = G.edgeEnds (pick p) := (hpick_ends p).symm
      _ = G.edgeEnds (pick q) := hEnds
      _ = s(q.val.out.1, q.val.out.2) := hpick_ends q
      _ = q.val := Sym2.mk_fst_out_snd_out q.val
  have hImage : Nat.card G.toSimpleGraph.edgeSet ≤ Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective pick hpick_inj
  have hHcard : Nat.card G.toSimpleGraph.edgeSet + 1 = Nat.card G.vertexSet := by
    have hLower := hHconn.card_vert_le_card_edgeSet_add_one
    omega
  have hTree : G.toSimpleGraph.IsTree :=
    (SimpleGraph.isTree_iff_connected_and_card).2 ⟨hHconn, hHcard⟩
  have hCardEq : Nat.card G.toSimpleGraph.edgeSet = Nat.card G.edgeSet := by omega
  have hCardFintype : Fintype.card G.toSimpleGraph.edgeSet = Fintype.card G.edgeSet := by
    simpa only [Nat.card_eq_fintype_card] using hCardEq
  have hPickBij : Function.Bijective pick :=
    (Fintype.bijective_iff_injective_and_card pick).2 ⟨hpick_inj, hCardFintype⟩
  have hSimple : G.Simple := {
    not_isLoopAt := by
      intro e x he
      let e' : G.edgeSet := ⟨e, he.edge_mem⟩
      obtain ⟨p, hp⟩ := hPickBij.2 e'
      let x' : G.vertexSet := ⟨x, he.left_mem⟩
      have hloopEnds : G.edgeEnds e' = s(x', x') :=
        (G.edgeEnds_eq_iff_isLink e' x' x').2 he
      have hpval : p.val = s(x', x') := by
        calc
          p.val = s(p.val.out.1, p.val.out.2) := (Sym2.mk_fst_out_snd_out p.val).symm
          _ = G.edgeEnds (pick p) := (hpick_ends p).symm
          _ = G.edgeEnds e' := congrArg G.edgeEnds hp
          _ = s(x', x') := hloopEnds
      have hpends : p.val.out.1 = p.val.out.2 := by
        rw [hpval]
        simp
      have hadj : G.toSimpleGraph.Adj p.val.out.1 p.val.out.2 := by
        rw [← SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]
        exact p.property
      exact hadj.1 hpends
    eq_of_isLink := by
      intro e f x y he hf
      let e' : G.edgeSet := ⟨e, he.edge_mem⟩
      let f' : G.edgeSet := ⟨f, hf.edge_mem⟩
      let x' : G.vertexSet := ⟨x, he.left_mem⟩
      let y' : G.vertexSet := ⟨y, he.right_mem⟩
      obtain ⟨p, hp⟩ := hPickBij.2 e'
      obtain ⟨q, hq⟩ := hPickBij.2 f'
      have hpel : p.val = s(x', y') := by
        calc
          p.val = s(p.val.out.1, p.val.out.2) := (Sym2.mk_fst_out_snd_out p.val).symm
          _ = G.edgeEnds (pick p) := (hpick_ends p).symm
          _ = G.edgeEnds e' := congrArg G.edgeEnds hp
          _ = s(x', y') := (G.edgeEnds_eq_iff_isLink e' x' y').2 he
      have hqel : q.val = s(x', y') := by
        calc
          q.val = s(q.val.out.1, q.val.out.2) := (Sym2.mk_fst_out_snd_out q.val).symm
          _ = G.edgeEnds (pick q) := (hpick_ends q).symm
          _ = G.edgeEnds f' := congrArg G.edgeEnds hq
          _ = s(x', y') := (G.edgeEnds_eq_iff_isLink f' x' y').2 hf
      have hpq : p = q := Subtype.ext (hpel.trans hqel.symm)
      have hef : e' = f' := hp.symm.trans ((congrArg pick hpq).trans hq)
      exact congrArg Subtype.val hef
  }
  letI : G.Simple := hSimple
  have hForestOf : (Graph.ofSimpleGraph G.toSimpleGraph).IsForest :=
    (Graph.isForest_ofSimpleGraph_iff).2 hTree.isAcyclic
  have hForest : G.IsForest :=
    (Graph.ofSimpleGraphToSimpleGraphIso G).isForest_iff.mpr hForestOf
  intro e he
  exact (Graph.isForest_iff_forall_isBridge.mp hForest) he

end HodgeAtoms
