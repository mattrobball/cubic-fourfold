module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceClassComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceClassComparison

public noncomputable section

namespace HodgeAtoms.Stack

/-- Unfolding characterization of `fixedSourceClassComparison`. -/
theorem fixedSourceClassComparison_iff {Lift : Type*} {A₀ A₁ : Type*}
    {H₀ H₁ : Type*} [AddGroup H₀] (obstruction : A₁)
    (difference : Lift → Lift → A₀) (toH₀ : A₀ → H₀) (toH₁ : A₁ → H₁)
    (ob : H₁) {FixedLift : Type*} (evaluate : Lift ≃ FixedLift)
    (torsor : Nonempty FixedLift → AddTorsor H₀ FixedLift) :
    fixedSourceClassComparison obstruction difference toH₀ toH₁ ob evaluate torsor ↔
      toH₁ obstruction = ob ∧
        ∀ x y : Lift,
          letI := torsor ⟨evaluate y⟩
          toH₀ (difference x y) +ᵥ evaluate y = evaluate x := by
  rfl

end HodgeAtoms.Stack
