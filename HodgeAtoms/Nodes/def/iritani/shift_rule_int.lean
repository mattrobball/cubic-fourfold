module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Let every element have exactly one expansion, let `S b` be maps with `S 0 = id` and
`S 1 ∘ S b = S (b + 1)`, and let `G` be a family of coefficients of expansions. If `S 1` moves the
coefficients by `d`, then `S b` moves them by `b d`, for every integer `b`. -/
@[blueprint "shift_rule_int"]
theorem shift_rule_int {Y E V : Type*} (Exp : Y → E → Prop) (hex : ∀ y, ∃ e, Exp y e)
    (huniq : ∀ y e e', Exp y e → Exp y e' → e = e') (S : ℤ → Y → Y) (h0 : ∀ y, S 0 y = y)
    (hS : ∀ b y, S 1 (S b y) = S (b + 1) y) (G : E → ℤ → V) (d : ℤ)
    (h1 : ∀ y e, Exp y e → ∃ e', Exp (S 1 y) e' ∧ ∀ m, G e' (m + d) = G e m)
    (b : ℤ) (y : Y) (e : E) (he : Exp y e) :
    ∃ e', Exp (S b y) e' ∧ ∀ m, G e' (m + b * d) = G e m := by
  have up (b : ℤ) (h : ∃ e', Exp (S b y) e' ∧ ∀ m, G e' (m + b * d) = G e m) :
      ∃ e', Exp (S (b + 1) y) e' ∧ ∀ m, G e' (m + (b + 1) * d) = G e m := by
    obtain ⟨e₁, h₁, hG₁⟩ := h
    obtain ⟨e₂, h₂, hG₂⟩ := h1 _ e₁ h₁
    refine ⟨e₂, hS b y ▸ h₂, fun m => ?_⟩
    rw [show m + (b + 1) * d = m + b * d + d by ring, hG₂, hG₁]
  have down (b : ℤ) (h : ∃ e', Exp (S (b + 1) y) e' ∧ ∀ m, G e' (m + (b + 1) * d) = G e m) :
      ∃ e', Exp (S b y) e' ∧ ∀ m, G e' (m + b * d) = G e m := by
    obtain ⟨e₂, h₂, hG₂⟩ := h
    obtain ⟨e₁, h₁⟩ := hex (S b y)
    obtain ⟨e₃, h₃, hG₃⟩ := h1 _ e₁ h₁
    refine ⟨e₁, h₁, fun m => ?_⟩
    rw [← hG₃, huniq _ e₃ e₂ (hS b y ▸ h₃) h₂, ← hG₂ m]
    congr 1
    ring
  induction b using Int.induction_on with
  | zero => exact ⟨e, (h0 y).symm ▸ he, fun m => by rw [zero_mul, add_zero]⟩
  | succ i ih => exact up i ih
  | pred i ih =>
    refine down (-(i : ℤ) - 1) ?_
    rw [sub_add_cancel]
    exact ih

end HodgeAtoms
