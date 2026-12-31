module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.Topology.PureDimension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch_public.concept_normalization_branch
@[expose] public section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace HodgeAtoms
noncomputable section
/-- The incidence relation for the nodal dual graph: an edge q joins the image components
containing its two distinct actual normalization branches. The component witnesses are
irreducible components of the canonical normalization, and their image closures are the
specified vertices. Thus self-nodes and distinct nodes with the same endpoint components are
retained. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph.child1"]
def dualGraphIncidence
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [LocallyOfFiniteType rho]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hqc : QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)))
    (hqs : QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))) :
    «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho → irreducibleComponents D → irreducibleComponents D → Prop := by
  let g := Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  have : QuasiCompact g := hqc
  have : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let nu := Scheme.Hom.fromNormalization g
  exact fun q v w =>
    ∃ (b₀ b₁ : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1), b₀ ≠ b₁ ∧
      ∃ (Z₀ Z₁ : Set N),
        Z₀ ∈ irreducibleComponents N ∧ Z₁ ∈ irreducibleComponents N ∧
        b₀.val ∈ Z₀ ∧ b₁.val ∈ Z₁ ∧
        v.1 = closure (nu '' Z₀) ∧ w.1 = closure (nu '' Z₁)
end
end HodgeAtoms
