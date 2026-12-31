module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Data.List.Perm.Basic

public section

namespace HodgeAtoms

/-- If operators `cᵢ` are conjugate to operators `c'ᵢ` by a map `R`, in that
`cᵢ (R a) = R (c'ᵢ a)` for all `i` and `a`, then folding `c` over a list starting at
`R v` is `R` of folding `c'` over the same list starting at `v`. -/
theorem foldl_apply_of_conj {α ι : Type*} (c c' : ι → α → α) (R : α → α)
    (hconj : ∀ i a, c i (R a) = R (c' i a)) (l : List ι) (v : α) :
    l.foldl (fun acc i => c i acc) (R v) = R (l.foldl (fun acc i => c' i acc) v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i _ ih =>
    simp only [List.foldl_cons]
    rw [hconj i v]
    exact ih (c' i v)

/-- At a fixed point of `R`, folding the conjugated operators over a list is `R` of
folding the original operators over the same list. -/
theorem foldl_apply_of_conj_of_fixed {α ι : Type*} (c c' : ι → α → α) (R : α → α)
    (hconj : ∀ i a, c i (R a) = R (c' i a)) (l : List ι) (v : α) (hv : R v = v) :
    l.foldl (fun acc i => c i acc) v = R (l.foldl (fun acc i => c' i acc) v) := by
  have h := foldl_apply_of_conj c c' R hconj l v
  rw [hv] at h
  exact h

end HodgeAtoms
