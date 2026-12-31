module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graphChild1

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

/-- For each ordinary node, interchanging its two normalization branches reverses incidence,
and those two branches and the uniqueness of the normalization component containing each point
give endpoint uniqueness for that edge. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph.child2"]
theorem dualGraphIncidence_graph_laws
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [LocallyOfFiniteType rho]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hqc : QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)))
    (hqs : QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))) :
    let g := Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := hqc
    letI : QuasiSeparated g := hqs
    let N := g.normalization
    let nu := g.fromNormalization
    (∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho,
      Nonempty (Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1)) →
    (∀ x : N, ∃! Y : Set D, Y ∈ irreducibleComponents D ∧
      ∃ Z : Set N, Z ∈ irreducibleComponents N ∧ x ∈ Z ∧ Y = closure (nu '' Z)) →
    (∀ q v w, dualGraphIncidence k D rho hD hqc hqs q v w ↔
      dualGraphIncidence k D rho hD hqc hqs q w v) ∧
    (∀ q, ∃ v w, dualGraphIncidence k D rho hD hqc hqs q v w) ∧
    (∀ q v w v' w', dualGraphIncidence k D rho hD hqc hqs q v w →
      dualGraphIncidence k D rho hD hqc hqs q v' w' → v = v' ∨ v = w') := by
  intro g N nu hBranches hComponent
  refine ⟨?_, ?_, ?_⟩
  · intro q v w
    constructor <;> rintro ⟨b₀, b₁, hne, Z₀, Z₁, hZ₀, hZ₁, hb₀, hb₁, hv, hw⟩ <;>
      exact ⟨b₁, b₀, hne.symm, Z₁, Z₀, hZ₁, hZ₀, hb₁, hb₀, hw, hv⟩
  · intro q
    obtain ⟨e⟩ := hBranches q
    have hne : e 0 ≠ e 1 := by
      intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
    obtain ⟨v, ⟨hv, Z₀, hZ₀, hb₀, hν₀⟩, _⟩ := hComponent (e 0).val
    obtain ⟨w, ⟨hw, Z₁, hZ₁, hb₁, hν₁⟩, _⟩ := hComponent (e 1).val
    exact ⟨⟨v, hv⟩, ⟨w, hw⟩, e 0, e 1, hne, Z₀, Z₁, hZ₀, hZ₁, hb₀, hb₁, hν₀, hν₁⟩
  · intro q v w v' w' h h'
    rcases h with ⟨b₀, b₁, _, Z₀, Z₁, hZ₀, _, hb₀, _, hv, _⟩
    rcases h' with ⟨b₀', b₁', hne', Z₀', Z₁', hZ₀', hZ₁', hb₀', hb₁', hv', hw'⟩
    have hmatch : b₀ = b₀' ∨ b₀ = b₁' := by
      obtain ⟨e⟩ := hBranches q
      have hneIndex : e.symm b₀' ≠ e.symm b₁' := fun h => hne' (e.symm.injective h)
      have hIndex : e.symm b₀ = e.symm b₀' ∨ e.symm b₀ = e.symm b₁' := by omega
      exact hIndex.imp (fun h => e.symm.injective h) (fun h => e.symm.injective h)
    rcases hmatch with rfl | rfl
    · exact Or.inl (Subtype.ext ((hComponent b₀.val).unique
        ⟨v.property, Z₀, hZ₀, hb₀, hv⟩ ⟨v'.property, Z₀', hZ₀', hb₀', hv'⟩))
    · exact Or.inr (Subtype.ext ((hComponent b₀.val).unique
        ⟨v.property, Z₀, hZ₀, hb₀, hv⟩ ⟨w'.property, Z₁', hZ₁', hb₁', hw'⟩))

end

end HodgeAtoms
