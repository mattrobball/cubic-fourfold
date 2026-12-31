module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws

public section

open TopologicalSpace

namespace HodgeAtoms

/-- The preferred scalar chart transition of a vector-bundle core is its coordinate change
between the indices selected at the two base points, evaluated at one. -/
@[blueprint "chartTransition_coreFiber_coordChange"]
theorem chartTransition_coreFiber_coordChange
    {K I X : Type} [NontriviallyNormedField K] [TopologicalSpace X]
    (Z : VectorBundleCore K X K I) {a b x : X}
    (ha : x ∈ (trivializationAt K Z.Fiber a).baseSet)
    (hb : x ∈ (trivializationAt K Z.Fiber b).baseSet) :
    chartTransition K X Z.Fiber a b x =
      Z.coordChange (Z.indexAt a) (Z.indexAt b) x 1 := by
  change ((trivializationAt K Z.Fiber a).coordChangeL K
    (trivializationAt K Z.Fiber b) x) 1 = _
  exact congrArg (fun f : K →L[K] K => f 1)
    (VectorBundleCore.trivializationAt_coordChangeL (Z := Z) ⟨ha, hb⟩)

end HodgeAtoms
