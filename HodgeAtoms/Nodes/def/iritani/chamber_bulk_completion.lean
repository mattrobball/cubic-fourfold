module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import TauCeti.Algebra.Module.GradedModule.Trivial
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open scoped DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

/-- The scalar chamber ring `ℂ[[C, θ]]` is the joint graded cone-bulk completion
with `ℂ` in degree zero. This scalar node fixes the coefficient field to `ℂ`,
specialising the general cone-bulk completion. -/
@[blueprint "iritani_chamber_bulk_completion"]
def chamberBulkCompletion (C : Type) [AddCommMonoid C] (deg : C →+ ℤ)
    (weight : C →+ ℝ) (hweight : ∀ c, 0 ≤ weight c)
    (d : {a : ℕ // 0 < a} → ℕ) :
    ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ) C deg weight d :=
  coneBulkGradedCompletion ℂ ℂ (TauCeti.trivialGrading ℂ ℂ)
    (DirectSum.Decomposition.isInternal _)
    (by simp [TauCeti.trivialGrading_zero])
    (fun u v x y => by
      rcases (TauCeti.mem_trivialGrading_iff ℂ ℂ).1 x.property with hu | hx
      · rcases (TauCeti.mem_trivialGrading_iff ℂ ℂ).1 y.property with hv | hy
        · simp [hu, hv, TauCeti.trivialGrading_zero]
        · rw [hy, mul_zero]
          exact Submodule.zero_mem _
      · rw [hx, zero_mul]
        exact Submodule.zero_mem _)
    C deg weight hweight d

end HodgeAtoms.BlowupCoefficientRings
