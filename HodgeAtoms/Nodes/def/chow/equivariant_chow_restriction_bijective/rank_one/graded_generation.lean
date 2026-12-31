module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms.Stack

/-- Let `c` lower the degree of a graded rational vector space by one, and let `p` be a map out
of each degree whose kernel lies in the image of `c`. A graded subspace stable under `c` on which
`p` is still onto is everything, as soon as the space vanishes in large degrees. -/
theorem graded_eq_top_of_exact {A C : ℤ → Type*} [∀ d, AddCommGroup (A d)]
    [∀ d, Module ℚ (A d)] [∀ d, AddCommGroup (C d)] [∀ d, Module ℚ (C d)]
    (c : ∀ d, A d →ₗ[ℚ] A (d - 1)) (p : ∀ d, A d →ₗ[ℚ] C d)
    (S : ∀ d, Submodule ℚ (A d))
    (lift : ∀ d (w : C d), ∃ y ∈ S d, p d y = w)
    (ker : ∀ d (y : A (d - 1)), p (d - 1) y = 0 → ∃ z : A d, c d z = y)
    (cap : ∀ d (y : A d), y ∈ S d → c d y ∈ S (d - 1))
    (D : ℤ) (vanish : ∀ d, D < d → Subsingleton (A d)) (d : ℤ) : S d = ⊤ := by
  have key : ∀ (n : ℕ) (d : ℤ), D < d + n → S d = ⊤ := by
    intro n
    induction n with
    | zero =>
      intro d hd
      have := vanish d (by simpa using hd)
      exact Submodule.eq_top_iff'.mpr fun y => by
        rw [Subsingleton.elim y 0]
        exact (S d).zero_mem
    | succ n ih =>
      intro d hd
      obtain ⟨e, rfl⟩ : ∃ e : ℤ, d = e - 1 := ⟨d + 1, by omega⟩
      refine Submodule.eq_top_iff'.mpr fun y => ?_
      obtain ⟨y₀, h₀, hy⟩ := lift (e - 1) (p (e - 1) y)
      obtain ⟨z, hz⟩ := ker e (y - y₀) (by rw [map_sub, hy, sub_self])
      have hs : c e z ∈ S (e - 1) := cap e z (by
        rw [ih e (by push_cast at hd; omega)]
        exact Submodule.mem_top)
      have h := (S (e - 1)).add_mem hs h₀
      rwa [hz, sub_add_cancel] at h
  exact key (D - d + 1).toNat d (by omega)

end HodgeAtoms.Stack
