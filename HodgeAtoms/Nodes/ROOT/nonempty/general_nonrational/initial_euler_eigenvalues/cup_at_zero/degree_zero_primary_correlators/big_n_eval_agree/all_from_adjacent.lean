module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib

public section

namespace HodgeAtoms

/-- A function on a finite ordinal is constant if consecutive values agree. -/
@[blueprint "big_n_eval_all_from_adjacent"]
theorem bigNEvalAllFromAdjacent {A : Type*} {n : ℕ} (f : Fin n → A)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n),
      f i = f ⟨i.val + 1, hi⟩) :
    ∀ i j : Fin n, f i = f j := by
  have hpath : ∀ a b : Fin n, a.val ≤ b.val → f a = f b := by
    intro a b hab
    have hwalk : ∀ d : ℕ, ∀ hd : a.val + d < n,
        f a = f ⟨a.val + d, hd⟩ := by
      intro d
      induction d with
      | zero =>
          intro hd
          apply congrArg f
          apply Fin.ext
          simp
      | succ d ih =>
          intro hd
          have hd' : a.val + d < n := by omega
          calc
            f a = f ⟨a.val + d, hd'⟩ := ih hd'
            _ = f ⟨a.val + Nat.succ d, hd⟩ := by
              exact (hstep ⟨a.val + d, hd'⟩ (by omega)).trans
                (congrArg f (Fin.ext (by simp; omega)))
    have hd : a.val + (b.val - a.val) < n := by omega
    have hend : (⟨a.val + (b.val - a.val), hd⟩ : Fin n) = b := by
      apply Fin.ext
      simp
      omega
    exact (hwalk (b.val - a.val) hd).trans (congrArg f hend)
  intro i j
  by_cases hij : i.val ≤ j.val
  · exact hpath i j hij
  · exact (hpath j i (by omega)).symm

end HodgeAtoms
