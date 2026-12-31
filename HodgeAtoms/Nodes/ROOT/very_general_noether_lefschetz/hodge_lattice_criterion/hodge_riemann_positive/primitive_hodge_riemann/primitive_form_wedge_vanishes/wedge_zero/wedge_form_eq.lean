module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_k_forms

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Transporting closedness and vanishing of the de Rham class of `ω₁ ∧ α` along `ω₁ = ω₂`. -/
theorem wedge_deRhamClassMap_eq_zero_of_form_eq
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (p q : ℕ)
    (ω₁ ω₂ : (smoothKForms (E := E) X).1 p) (h : ω₁ = ω₂)
    (α : (closedForms E X).1 q)
    (hclosed : (wedgeAlgebra (𝓘(ℝ, E)) X).1 p q ω₁ α.1 ∈ (closedForms E X).1 (p + q))
    (hcl : deRhamClassMap (E := E) X (p + q)
      ⟨(wedgeAlgebra (𝓘(ℝ, E)) X).1 p q ω₁ α.1, hclosed⟩ = 0) :
    ∃ hclosed' : (wedgeAlgebra (𝓘(ℝ, E)) X).1 p q ω₂ α.1 ∈ (closedForms E X).1 (p + q),
      deRhamClassMap (E := E) X (p + q)
        ⟨(wedgeAlgebra (𝓘(ℝ, E)) X).1 p q ω₂ α.1, hclosed'⟩ = 0 := by
  subst h
  exact ⟨hclosed, hcl⟩

end HodgeAtoms
