module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Complex.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Tuple.Basic

public section
namespace HodgeAtoms

/-- Move the distinguished marking past a tuple of insertions. The labels may
carry both the cohomology class and the power of its cotangent line. -/
theorem bulkTRR_rotate_of_adjacent {I : Type*} (odd : I → Bool)
    (n : ℕ) (F : (Fin (n+1) → I) → ℂ)
    (swap : ∀ (v : Fin (n+1) → I) (a b : Fin (n+1)), b.val = a.val + 1 →
      F v = (if odd (v a) ∧ odd (v b) then (-1 : ℂ) else 1) * F (v ∘ Equiv.swap a b))
    (z : I) (w : Fin n → I) :
    F (Fin.cons z w) =
      (-1 : ℂ) ^ (if odd z then (List.ofFn w).countP odd else 0) * F (Fin.snoc w z) := by
  classical
  induction n with
  | zero =>
    have h : Fin.cons (α := fun _ => I) z w = Fin.snoc w z := by
      funext j
      refine Fin.cases ?_ (fun i => Fin.elim0 i) j
      rw [Fin.cons_zero]; exact (Fin.snoc_last (α := fun _ : Fin 1 => I) z w).symm
    simp [h]
  | succ n ih =>
    let y := w 0
    let r := Fin.tail w
    have hw : Fin.cons (α := fun _ => I) y r = w := Fin.cons_self_tail w
    rw [← hw, List.ofFn_cons, List.countP_cons, ← Fin.cons_snoc_eq_snoc_cons]
    let G : (Fin (n+1) → I) → ℂ := fun v => F (Fin.cons y v)
    have sg : ∀ (v : Fin (n+1) → I) (a b : Fin (n+1)), b.val = a.val + 1 →
        G v = (if odd (v a) ∧ odd (v b) then (-1 : ℂ) else 1) * G (v ∘ Equiv.swap a b) := by
      intro v a b hab
      simpa only [Fin.cons_comp_swap_succ, Fin.cons_succ, G] using
        swap (Fin.cons y v) a.succ b.succ (congrArg Nat.succ hab)
    let v : Fin (n+2) → I := Fin.cons z (Fin.cons y r)
    have hv : v ∘ Equiv.swap 0 (Fin.succ 0) = Fin.cons y (Fin.cons z r) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [v, Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [v, Function.comp_apply, Equiv.swap_apply_right, Fin.cons_succ, Fin.cons_zero]
      simp only [v, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero i.succ) (mt Fin.succ_inj.mp (Fin.succ_ne_zero i)), Fin.cons_succ]
    have h := swap v 0 (Fin.succ 0) rfl
    rw [hv] at h
    refine h.trans ?_
    change (if odd z ∧ odd y then (-1 : ℂ) else 1) * G (Fin.cons z r) =
      _ * G (Fin.snoc r z)
    rw [ih G sg r]
    cases hz : odd z <;> cases hy : odd y <;>
      simp [pow_add, mul_assoc, mul_comm, mul_left_comm]

end HodgeAtoms
