module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.projection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

/-!
# Marking relabeling of the universal curve over the prestable curve stack

The marking-relabeling self-transformation `curvePseudofunctorReindex n σ` of the universal
marked curve is whiskered along the forgetful pseudofunctor to schemes and restricted to the
universal prestable curve over a base scheme `S`. Extending it to a map of bundled stacks over
`S` by `StackOver.ofSliceMap` gives a fibrewise equivalence. Its compatibility with the
projection to the prestable curve stack is the restriction of `curveReindex_projection_iso`.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeAtoms.Stack

universe u

/-- The marking-relabeling self-transformation of the universal prestable curve over `S`,
obtained by whiskering `curvePseudofunctorReindex n σ` along the forgetful pseudofunctor to
schemes and extending to bundled stacks over `S`, is a fibrewise equivalence. -/
theorem universalPrestableCurveRelabel_isFiberwiseEquiv (n : ℕ) (σ : Equiv.Perm (Fin n))
    (S : Scheme.{u})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{u} n).over S).obj ⟨U⟩))
    (hS : ((universalPrestableCurve.{u} n).over S).IsStack (Scheme.fppfTopology.over S)) :
    (StackOver.ofSliceMap (F := (universalPrestableCurve.{u} n).over S) hG hG hS hS
      ((Over.forget S).op.toPseudofunctor.whiskerLeft
        (curvePseudofunctorReindex.{u} n σ))).left.IsFiberwiseEquiv := by
  apply StackOver.ofSliceMap_isFiberwiseEquiv
  intro U
  rw [Pseudofunctor.whiskerLeft_app]
  exact curvePseudofunctorReindex_app_isEquivalence n σ ⟨op U.left⟩

/-- Forgetting the additional section intertwines the marking relabeling of the universal
prestable curve with the marking relabeling of the prestable curve stack. -/
noncomputable def universalPrestableCurveRelabel_projection_iso (n : ℕ) (σ : Equiv.Perm (Fin n))
    (S : Scheme.{u}) :
    ((Over.forget S).op.toPseudofunctor.whiskerLeft
        (curvePseudofunctorReindex.{u} n σ) ≫
      (universalPrestableCurve.{u} n).projectionOver S) ≅
    ((universalPrestableCurve.{u} n).projectionOver S ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft
        (markedCurveStackReindex.{u} n σ)) := by
  let abs := (Over.forget S).op.toPseudofunctor
  let h := curveReindex_projection_iso.{u} n σ
  let hW :
      abs.whiskerLeft
        (curvePseudofunctorReindex.{u} n σ ≫ MarkedCurveSections.projection.{u} n) ≅
      abs.whiskerLeft
        (MarkedCurveSections.projection.{u} n ≫ markedCurveStackReindex.{u} n σ) :=
    { hom := abs.whiskerLeft₂ h.hom
      inv := abs.whiskerLeft₂ h.inv
      hom_inv_id := by
        rw [← abs.whiskerLeft₂_comp, h.hom_inv_id, abs.whiskerLeft₂_id]
      inv_hom_id := by
        rw [← abs.whiskerLeft₂_comp, h.inv_hom_id, abs.whiskerLeft₂_id] }
  exact (abs.whiskerLeftComp (curvePseudofunctorReindex.{u} n σ)
      (MarkedCurveSections.projection.{u} n)).symm ≪≫
    hW ≪≫
    (abs.whiskerLeftComp (MarkedCurveSections.projection.{u} n)
      (markedCurveStackReindex.{u} n σ))

end HodgeAtoms.Stack
