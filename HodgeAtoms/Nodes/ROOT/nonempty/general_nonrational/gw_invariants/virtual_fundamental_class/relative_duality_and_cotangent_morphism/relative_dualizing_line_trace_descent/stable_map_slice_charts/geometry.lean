module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.universal_curve_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

variable (B : Scheme.{0}) (n : ℕ)
  (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
  (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
  (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
  (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))

/-- The stack of prestable genus-zero marked curves over any base scheme is algebraic. -/
theorem prestableCurveSlice_isAlgebraicStack :
    IsAlgebraicStack (StackOver.ofSlice (prestableCurveStack n B) hBG hBS).X := by
  obtain ⟨_, _, h, -⟩ := diagonalAndMarkedAtlas B n
  exact h

/-- The universal prestable genus-zero marked curve over any base scheme is an algebraic stack. -/
theorem universalCurveSlice_isAlgebraicStack :
    IsAlgebraicStack (StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS).X := by
  obtain ⟨hBG, hBS, h, -⟩ := diagonalAndMarkedAtlas B n
  have hq := universalCurveSlice_isRepresentableWith B n
  exact isAlgebraicStack_of_representable
    (X := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS).X)
    (Y := (StackOver.ofSlice (prestableCurveStack n B) hBG hBS).X)
    (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))
    ⟨hq.1, hq.2.1, fun T t => (hq.2.2 T t).imp fun _ _ => trivial⟩ h

/-- The universal curve of a family of prestable curves over a Deligne–Mumford stack is a
Deligne–Mumford stack. -/
theorem universalCurveSlice_pullback_isDeligneMumford {M : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M)
    (p : StackInGroupoids.Hom M (StackOver.ofSlice (prestableCurveStack n B) hBG hBS).X) :
    let q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n B) hBG hBS).X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    IsDeligneMumford (twoFibreProductStack p q) := by
  intro q
  have hq := universalCurveSlice_isRepresentableWith B n
  exact twoFibreProductStack_isDeligneMumford p q hM
    (prestableCurveSlice_isAlgebraicStack B n hBG hBS)
    (universalCurveSlice_isAlgebraicStack B n hCG hCS)
    ⟨hq.1, hq.2.1, fun T t => (hq.2.2 T t).imp fun _ _ => trivial⟩

end HodgeAtoms.Stack
