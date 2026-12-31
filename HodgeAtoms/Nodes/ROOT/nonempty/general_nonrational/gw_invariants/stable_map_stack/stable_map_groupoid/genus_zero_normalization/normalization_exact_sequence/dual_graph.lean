module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graphChild2
public import Mathlib.Combinatorics.Graph.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

variable
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [IsProper rho]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra k (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries k)) ∨
        Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) k ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k))))))

/-- For every algebraically closed field k and every proper reduced k-scheme D of pure
dimension one with the smooth-point or ordinary-node completed-local-ring alternatives, the
unweighted dual incidence graph has all irreducible components of D as vertices and all
ordinary nodes as edges. An edge is linked exactly to the image components containing its two
actual normalization branches. The native Mathlib graph retains loops and repeated edges; no
connectedness, simplicity, tree, genus, stability, or marking condition is included. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph"]
def dualGraph :
    Graph (irreducibleComponents D) («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho) :=
  withIncidence.val
where
  /-- The dual graph with vertex-edge incidence relation. -/
  withIncidence :
      letI : LocallyOfFiniteType rho := (isProper_iff rho).1 ‹IsProper rho› |>.2.2
      have hPure : TauCeti.IsPureDimensional 1 D :=
        TauCeti.isPureDimensional_iff.mpr (fun Z hZ => by
          change topologicalKrullDim Z = 1
          exact hDim Z hZ)
      {G : Graph (irreducibleComponents D) («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho) //
        ∀ q v w, G.IsLink q v w ↔
          dualGraphIncidence k D rho hPure
            (generic_residue_field_coproduct_quasi_compact k D rho)
            (generic_residue_field_coproduct_quasi_separated k D rho) q v w} := by
    let hgeom :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
        k D rho hDim hCompleted
    letI : LocallyOfFiniteType rho := (isProper_iff rho).1 ‹IsProper rho› |>.2.2
    have hPure : TauCeti.IsPureDimensional 1 D :=
      TauCeti.isPureDimensional_iff.mpr (fun Z hZ => by
        change topologicalKrullDim Z = 1
        exact hDim Z hZ)
    let hqc := generic_residue_field_coproduct_quasi_compact k D rho
    let hqs := generic_residue_field_coproduct_quasi_separated k D rho
    have laws := dualGraphIncidence_graph_laws k D rho hPure hqc hqs
      (fun q => (two_branches_and_residue_maps k D rho q).2.1)
      (by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hComponent⟩ := hgeom.2.2.2
        exact hComponent)
    let leftEndpoint (q) := Classical.choose (laws.2.1 q)
    -- The right endpoint of the edge.
    let rightEndpoint (q) := Classical.choose (Classical.choose_spec (laws.2.1 q))
    -- The banana graph for a given edge.
    let edgeGraph (q) := Graph.banana (leftEndpoint q) (rightEndpoint q) {q}
    have edge_mem (q) : q ∈ (edgeGraph q).edgeSet := by
      simp [edgeGraph]
    -- The graph G constructed with universal vertex and edge sets.
    let G : Graph _ _ := {
      vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun q => (edgeGraph q).IsLink q
      edge_mem_iff_exists_isLink := fun q =>
        iff_of_true (Set.mem_univ q) (Graph.exists_isLink_of_mem_edgeSet (edge_mem q))
      isLink_symm := fun {q} _ => (edgeGraph q).isLink_symm (edge_mem q)
      eq_or_eq_of_isLink_of_isLink := by
        intro q _ _ _ _ h h'
        exact Graph.IsLink.left_eq_or_eq (G := edgeGraph q) h h'
      left_mem_of_isLink := by simp }
    refine ⟨G, ?_⟩
    intro q v w
    have anchor : dualGraphIncidence k D rho hPure hqc hqs q (leftEndpoint q) (rightEndpoint q) :=
      Classical.choose_spec (Classical.choose_spec (laws.2.1 q))
    have reverseAnchor := (laws.1 q _ _).mp anchor
    change (edgeGraph q).IsLink q v w ↔ dualGraphIncidence k D rho hPure hqc hqs q v w
    simp only [edgeGraph, Graph.banana_isLink, Set.mem_singleton_iff, true_and]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact anchor
      · exact reverseAnchor
    · intro h
      have hswap := (laws.1 q v w).mp h
      have hv := laws.2.2 q _ _ _ _ h anchor
      have hw := laws.2.2 q _ _ _ _ hswap anchor
      have hleft := laws.2.2 q _ _ _ _ anchor h
      have hright := laws.2.2 q _ _ _ _ reverseAnchor h
      grind only


end

end HodgeAtoms
