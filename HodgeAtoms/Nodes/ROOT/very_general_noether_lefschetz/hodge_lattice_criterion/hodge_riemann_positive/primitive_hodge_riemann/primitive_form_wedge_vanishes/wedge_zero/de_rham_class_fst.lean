module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The first projection of `deRhamClass` applied to a closed form is `deRhamClassMap`. -/
theorem deRhamClass_fst_apply
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (k : ℕ) (β : (closedForms E X).1 k) :
    (deRhamClass (E := E) X).1 k β = deRhamClassMap (E := E) X k β := by
  rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap]
  rfl

end HodgeAtoms
