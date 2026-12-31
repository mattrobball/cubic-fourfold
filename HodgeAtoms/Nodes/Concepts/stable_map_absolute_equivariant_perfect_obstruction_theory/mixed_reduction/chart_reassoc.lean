module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classifier_agreement
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_classifier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_agreement
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_eval
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_kernel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.family_kernel
public section
open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- The two parenthesizations needed for the action classifier and the
common section have the same components as the given family isomorphism. -/
theorem mixedChartReassoc {P N E B G : SchPseudofunctor.{0}} (m : P ⟶ N) (φ : N ⟶ E)
    (p : E ⟶ B) (b : B ⟶ G) (v : P ⟶ G)
    (w₀ : (m ≫ φ) ≫ p ≫ b ≅ v) :
    ∃ (w₁ : m ≫ φ ≫ p ≫ b ≅ v) (w : m ≫ (φ ≫ p) ≫ b ≅ v),
      ∀ V (x : P.obj V),
      cellAt w₁.hom V x = cellAt w₀.hom V x ∧ cellAt w.hom V x = cellAt w₁.hom V x ∧
        cellAt w.inv V x = cellAt w₁.inv V x := by
  let w₁ := (α_ m φ (p ≫ b)).symm ≪≫ w₀
  let w := whiskerLeftIso m (α_ φ p b) ≪≫ w₁
  exact ⟨w₁,w,fun V x => ⟨Category.id_comp _, Category.id_comp _, Category.comp_id _⟩⟩

end HodgeAtoms.Stack
