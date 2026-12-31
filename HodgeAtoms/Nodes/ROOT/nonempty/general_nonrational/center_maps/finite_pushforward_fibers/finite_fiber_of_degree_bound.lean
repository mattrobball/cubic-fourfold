module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

public section

@[blueprint "ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.finite_fiber_of_degree_bound"]
theorem HodgeAtoms.finite_fiber_of_degree_bound
    (α β : Type) (f : α → β) (dα : α → ℝ) (dβ : β → ℝ)
    (hdegree : ∀ x : α, dα x = dβ (f x))
    (hfinite : ∀ E : ℝ, {x : α | dα x ≤ E}.Finite) :
    ∀ b : β, {x : α | f x = b}.Finite := by
  intro b
  apply (hfinite (dβ b)).subset
  intro x hx
  change f x = b at hx
  change dα x ≤ dβ b
  rw [hdegree x, hx]
