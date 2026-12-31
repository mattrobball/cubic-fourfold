module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Field.Rat

public section

namespace HodgeAtoms.Stack

/-- Free linear-algebra step for stage independence: if two stage operations become equal
after flat pullback to a common stage, and that flat pullback is injective, then the stage
operations agree. The stage evaluations are linear equivalences and all other maps are
linear; no geometry is used. -/
theorem stage_eq_of_common {V V' W₁ W₂ W₁' W₂' U : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
    [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]
    [AddCommGroup W₁'] [Module ℚ W₁'] [AddCommGroup W₂'] [Module ℚ W₂']
    [AddCommGroup U] [Module ℚ U]
    (t₁ : V →ₗ[ℚ] W₁) (t₂ : V →ₗ[ℚ] W₂)
    (s₁ : V' ≃ₗ[ℚ] W₁') (s₂ : V' ≃ₗ[ℚ] W₂')
    (a₁ : W₁ →ₗ[ℚ] W₁') (a₂ : W₂ →ₗ[ℚ] W₂')
    (f₁' : W₁' →ₗ[ℚ] U) (f₂' : W₂' →ₗ[ℚ] U)
    (hf₁' : Function.Injective f₁')
    (hcompat' : ∀ y, f₁' (s₁ y) = f₂' (s₂ y))
    (hcommon : ∀ x, f₁' (a₁ (t₁ x)) = f₂' (a₂ (t₂ x))) (x : V) :
    s₁.symm (a₁ (t₁ x)) = s₂.symm (a₂ (t₂ x)) := by
  have e : s₁ (s₁.symm (a₁ (t₁ x))) = s₁ (s₂.symm (a₂ (t₂ x))) := by
    apply hf₁'
    rw [LinearEquiv.apply_symm_apply, hcommon x, hcompat' (s₂.symm (a₂ (t₂ x))),
      LinearEquiv.apply_symm_apply]
  have := congrArg (fun w => s₁.symm w) e
  simpa using this

end HodgeAtoms.Stack
