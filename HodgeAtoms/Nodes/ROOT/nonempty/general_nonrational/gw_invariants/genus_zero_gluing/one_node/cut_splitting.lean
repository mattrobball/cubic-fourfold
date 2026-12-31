module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.split_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_node_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- **Splitting of the virtual class at one node.** The virtual class of the stable maps with a chosen
node, which separates the class into `β₁` and `β₂`, is the refined Gysin pullback of the product of
the virtual classes of the two pieces along the locus where the two values at the node agree. -/
theorem OneNodeCut.splitClass_isNodeClass {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    (hβ : β₁ + β₂ = β) {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) : C.glue.IsNodeClass C.splitClass := by
  obtain ⟨c, node, glued⟩ := C.exists_nodeClass_isGluedVirtualClass hβ
  rw [(C.splitClass_isGluedVirtualClass hβ).unique glued]
  exact node

end HodgeAtoms
