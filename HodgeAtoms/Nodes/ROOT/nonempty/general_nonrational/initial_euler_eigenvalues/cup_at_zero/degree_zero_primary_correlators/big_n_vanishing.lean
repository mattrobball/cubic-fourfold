module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_pushforward
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Degree-zero correlators with more than three markings vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_vanishing"]
theorem big_n_vanishing (Y : SmoothProjectiveComplexVariety) :
    ∀ (n : ℕ), 3 < n → ∀ (γ : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      primaryCorrelator Y n 0 γ = 0 := by
  intro n hn γ
  have hA := big_n_eval_agree Y n hn
  have hPush := big_n_eval_pushforward Y n hn hA
  unfold primaryCorrelator
  dsimp only
  split
  · simp
  · rename_i d hd
    simp only [hPush, map_zero, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rfl

end HodgeAtoms
