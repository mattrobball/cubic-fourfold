module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.geometry

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Let `S` be smooth of relative dimension `d` over a field. The stack of genus-zero prestable curves
with `n` markings over schemes over `S` is a smooth algebraic stack over `S` of dimension
`n - 3 + d`. -/
theorem prestableCurveStack_smoothAlgebraicStackOfDimension (n : ℕ) {k : Type} [Field k]
    {S : Scheme.{0}} {d : ℕ} (s : S ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension d s]
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (hS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)) :
    SmoothAlgebraicStackOfDimension (StackOver.ofSlice (prestableCurveStack n S) hG hS)
      ((n : ℤ) - 3 + d) :=
  ⟨prestableCurveSlice_isAlgebraicStack S n hG hS, prestableCurveStack_smooth n hG hS, fun x =>
    prestableCurveStack_hasDimensionAt_of_smooth_base n s hG hS x fun r hr M U =>
      stableMarkedCurveScheme_smooth r hr M U⟩

end HodgeAtoms.Stack
