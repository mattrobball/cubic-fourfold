module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_stack_equivalence
import Mathlib.CategoryTheory.Equivalence

/-!
# Marking relabeling of the prestable curve stack is fibrewise an equivalence

The marking-relabeling self-transformation `markedCurveStackReindex n σ` of `markedCurveStack n`
is whiskered along the forgetful pseudofunctor from `S`-schemes to schemes, giving the
marking-relabeling self-transformation of `prestableCurveStack n S`. Extending it to a map of
bundled stacks over `S` by `StackOver.ofSliceMap`, it becomes a fibrewise equivalence by
`StackOver.ofSliceMap_isFiberwiseEquiv` and the fibre-level equivalence
`markedCurveStackReindex_app_isEquivalence`.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The marking-relabeling self-transformation of `prestableCurveStack n S` induced by
whiskering `markedCurveStackReindex n σ` along the forgetful pseudofunctor to schemes, extended to
bundled stacks over `S`, is a fibrewise equivalence. -/
theorem prestableCurveRelabel_isFiberwiseEquiv (n : ℕ) (σ : Equiv.Perm (Fin n))
    (S : Scheme.{0})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨U⟩))
    (hS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)) :
    (StackOver.ofSliceMap (F := prestableCurveStack n S) hG hG hS hS
      ((Over.forget S).op.toPseudofunctor.whiskerLeft
        (markedCurveStackReindex n σ))).left.IsFiberwiseEquiv := by
  apply StackOver.ofSliceMap_isFiberwiseEquiv
  intro U
  exact markedCurveStackReindex_app_isEquivalence n σ U.left

end HodgeAtoms.Stack
