module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_sum

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- **Splitting over the curves of the two pieces.** The refined Gysin pullback, along the locus where the
two values at the node agree, of the product of the virtual classes of the two pieces is the virtual class
of the maps from the glued curves, over the product of the stacks of prestable curves of the pieces. -/
theorem OneNodeCut.splitClass_isGluedVirtualClass {Y : SmoothProjectiveComplexVariety}
    {β₁ β₂ β : H₂(Y)} (hβ : β₁ + β₂ = β) {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) :
    IsGluedVirtualClass matched(C.test,C.ι,C.x,M(Y,n₁,β₁)) matched(C.test,C.ι,C.y,M(Y,n₂,β₂)) C.p
      C.splitClass := by
  obtain ⟨hY, hT, smooth, test, i, hi₀, hi, hv₁, hv₂, g, G, q, hq, flat, pure, hf, hg, gysin⟩ :=
    C.exists_diagonalModel
  obtain ⟨T₁, T₂, D, hD, a₁, a₂, p, E, hE, r₁, r₀, W, hd, hc⟩ :=
    exists_prestableProduct C.left_dm C.right_dm C.product_dm C.x C.y C.product
  have glued := isGluedVirtualClass_refinedGysin hβ C.product_dm C.x C.y C.product T₁ T₂ hD a₁ a₂ p E hE W hd
    hY hT smooth test i hi₀ hi hv₁ hv₂ g G _ hc
  have moved := glued.of_equiv (twoFibreProduct_dmFiniteType hY hT C.product_dm i test)
    (twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test) q hq flat pure
    (nonempty_cell_over q _ (StackOver.twoFibreProductFst C.test C.ι) C.x hf)
    (nonempty_cell_over q _ (StackOver.twoFibreProductFst C.test C.ι) C.y hf) hg
  exact Eq.mpr (congrArg (IsGluedVirtualClass _ _ _) (gysin _ _)) moved

end HodgeAtoms
