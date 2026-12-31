module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.graded_conormal_diff
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.graded_conormal_diff

public noncomputable section

namespace HodgeAtoms

section GradedConormalApi

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
variable {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ]
variable (𝒜 : Λ → Submodule k B) [GradedAlgebra 𝒜]

/-- `movingIdeal 𝒜` is the ideal spanned by the elements of nonzero weight. -/
theorem movingIdeal_eq_span :
    movingIdeal 𝒜 = Ideal.span { b : B | ∃ χ : Λ, χ ≠ 0 ∧ b ∈ 𝒜 χ } := by
  rfl

end GradedConormalApi

end HodgeAtoms
