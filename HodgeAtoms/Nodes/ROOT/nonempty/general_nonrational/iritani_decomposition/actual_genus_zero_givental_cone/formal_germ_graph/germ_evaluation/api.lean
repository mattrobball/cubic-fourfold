module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph

public section

namespace HodgeAtoms

/-- Unfolding equation for `germEvaluation`: the formal sum of ordered monomial products in `τ`
multiplied on the right by the coefficients `f m`. -/
theorem germEvaluation_def {A : Type} [Ring A] [TopologicalSpace A] {L : ℕ}
    (f : ((ℕ ×ₗ Fin L) →₀ ℕ) → A) (τ : ℕ → Fin L → A) :
    germEvaluation f τ =
      ∑' m, ((m.support.sort (· ≤ ·)).map fun j => τ (ofLex j).1 (ofLex j).2 ^ m j).prod * f m := by
  rfl

end HodgeAtoms
