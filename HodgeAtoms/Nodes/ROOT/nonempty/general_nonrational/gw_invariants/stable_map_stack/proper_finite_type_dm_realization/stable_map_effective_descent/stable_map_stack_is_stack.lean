module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_effective_descent


@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- The stable-map pseudofunctor on schemes over `Spec ℂ` is an fppf stack. Morphisms glue
uniquely and descent data over covering sieves come from stable maps over the base. -/
@[blueprint "stable_map_stack_is_stack"]
theorem stableMapSliceIsStack (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.over.hom n
    let J := Scheme.fppfTopology.over (Spec (.of ℂ))
    F.IsStack J := by
  let F := HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.over.hom n
  let J := Scheme.fppfTopology.over (Spec (.of ℂ))
  exact
    { toIsPrestack := stableMapSliceIsPrestack Y.over.hom n
      essSurj_of_sieve := by
        intro S R hR
        exact stableMapSliceEffectiveDescent Y n S R hR }

end HodgeAtoms.HilbertGraph
