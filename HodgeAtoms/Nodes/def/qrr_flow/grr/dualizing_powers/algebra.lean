module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- The powers of a class `Ψ` at a new marking on pulled back classes. The classes `D i` are those of
the sections `S i`, `Q i` is the class at the marking `i` after pullback, and `q i` that before. -/
theorem qrrFlowGRRDualizingLine_power_algebra {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {n : ℕ} (Ψ K : Module.End ℚ V) (D Q : Fin n → Module.End ℚ V)
    (P : W →ₗ[ℚ] V) (S : Fin n → (W →ₗ[ℚ] V)) (q : Fin n → Module.End ℚ W)
    (sum : ∀ v, Ψ v = K v + ∑ i, D i v) (commK : ∀ i v, D i (K v) = K (D i v))
    (commQ : ∀ i j v, D i (Q j v) = Q j (D i v)) (divisor : ∀ i w, D i (P w) = S i w)
    (compare : ∀ i w, Q i (P w) = P (q i w) + S i w) (diag : ∀ i w, Q i (S i w) = 0)
    (off : ∀ i j w, j ≠ i → Q j (S i w) = S i (q j w)) (new : ∀ i w, Ψ (S i w) = 0)
    (j : ℕ) (w : W) :
    (Ψ ^ j) (P w) - (if 1 ≤ j then ∑ i, S i ((q i ^ (j - 1)) w) else 0) = (K ^ j) (P w) := by
  have self : ∀ i w, D i (S i w) = - S i (q i w) := by
    intro i w
    have h := commQ i i (P w)
    rw [compare, map_add, divisor, divisor, diag] at h
    exact eq_neg_of_add_eq_zero_right h
  have other : ∀ i k w, k ≠ i → D i (S k w) = 0 := by
    intro i k w hk
    have h := commQ i k (P w)
    rw [compare, map_add, divisor, divisor, off i k w hk] at h
    exact add_eq_left.mp h
  have push : ∀ i w, K (S i w) = S i (q i w) := by
    intro i w
    have h := sum (S i w)
    rw [new, Finset.sum_eq_single i (fun k _ hk => other k i w (Ne.symm hk))
      (fun h => absurd (Finset.mem_univ i) h), self, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h.symm
  have pushPow : ∀ (t : ℕ) i w, (K ^ t) (S i w) = S i ((q i ^ t) w) := by
    intro t i w
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', pow_succ']
      exact (congrArg K ih).trans (push i _)
  have commPow : ∀ (t : ℕ) i v, D i ((K ^ t) v) = (K ^ t) (D i v) := by
    intro t i v
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ']
      exact (commK i _).trans (congrArg K ih)
  have main : ∀ t : ℕ, (Ψ ^ (t + 1)) (P w) = (K ^ (t + 1)) (P w) + ∑ i, S i ((q i ^ t) w) := by
    have step : ∀ t : ℕ, Ψ ((K ^ t) (P w)) = (K ^ (t + 1)) (P w) + ∑ i, S i ((q i ^ t) w) := by
      intro t
      rw [sum, pow_succ']
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [commPow, divisor, pushPow]
    intro t
    induction t with
    | zero => simpa using step 0
    | succ t ih =>
      rw [pow_succ']
      refine (congrArg Ψ ih).trans ?_
      rw [map_add, map_sum, Finset.sum_eq_zero fun i _ => new i _, add_zero, step]
  cases j with
  | zero => simp
  | succ t =>
    rw [ite_eq_left (Nat.succ_le_succ (Nat.zero_le t)), main, Nat.add_sub_cancel, add_sub_cancel_right]

end HodgeAtoms
