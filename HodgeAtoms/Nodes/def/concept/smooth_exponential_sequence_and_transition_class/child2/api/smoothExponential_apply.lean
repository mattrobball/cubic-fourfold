module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2
import all HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2

public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The value of the smooth exponential morphism on a local smooth function is its pointwise
complex exponential. -/
@[blueprint "HodgeAtoms.smoothExponential_apply"]
theorem smoothExponential_apply
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (U : Opens M)
    (f : (smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).obj.obj (op U))
    (x : U) :
    (((Additive.toMul ((smoothExponential d M).hom.app (op U) f)).val).1 x : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((Additive.toMul f).1 x : ℂ)) := by
  rfl

end HodgeAtoms
