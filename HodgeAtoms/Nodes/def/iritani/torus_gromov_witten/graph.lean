module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

open Polynomial

/-- Testing the two graphs of natural powers for each diagonal rescaling
suffices to recover every nonnegative specialization. -/
theorem torusGromovWitten_graph {K : Type*} [Field K] [CharZero K]
    (F : ℤ → ℤ → Polynomial K → Prop)
    (single : ∀ a b p q, F a b p → F a b q → p = q)
    (p : MvPolynomial Bool K)
    (first : ∀ n : ℕ, F 1 n (MvPolynomial.aeval
      (fun i : Bool => if i then X else C (n : K) * X) p))
    (diag : ∀ b : ℕ, ∃ q : MvPolynomial Bool K,
      (∀ n : ℕ, F 1 (b * n : ℕ) (MvPolynomial.aeval
        (fun i : Bool => if i then X else C (n : K) * X) q)) ∧
      (∀ n : ℕ, F n b (MvPolynomial.aeval
        (fun i : Bool => if i then C (n : K) * X else X) q))) :
    ∀ a b : ℕ, F a b (MvPolynomial.aeval
      (fun i : Bool => if i then C (a : K) * X else C (b : K) * X) p) := by
  intro a b
  obtain ⟨q, hq, hq'⟩ := diag b
  let E (r : MvPolynomial Bool K) (x y : Polynomial K) :=
    MvPolynomial.aeval (fun i : Bool => if i then x else y) r
  have line (r : MvPolynomial Bool K) (x y z w : Polynomial K) :
      ∃ P : Polynomial (Polynomial K), ∀ t, P.eval t = E r (x + t*z) (y + t*w) := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      exact ⟨C (algebraMap K (Polynomial K) c), fun t => by simp [E]⟩
    | add u v hu hv =>
      obtain ⟨U, hU⟩ := hu
      obtain ⟨V, hV⟩ := hv
      exact ⟨U + V, fun t => by simp [hU, hV, E]⟩
    | mul_X u i hu =>
      obtain ⟨U, hU⟩ := hu
      refine ⟨U * (if i then C x + X * C z else C y + X * C w), ?_⟩
      intro t
      cases i <;> simp [hU, E] <;> exact Or.inl (mul_comm _ _)
  have atX (x : Polynomial K) (n : ℕ) :
      E q x (C (n : K) * x) = E p x (C ((b*n : ℕ) : K) * x) := by
    have sub (r : MvPolynomial Bool K) (m : ℕ) :
        aeval x (E r X (C (m : K) * X)) = E r x (C (m : K) * x) := by
      unfold E
      rw [← AlgHom.comp_apply]
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp
    rw [← sub, ← sub]
    exact congrArg (aeval x) (single _ _ _ _ (hq n) (first (b*n)))
  have allY (x : Polynomial K) (hx : x ≠ 0) (y : Polynomial K) :
      E q x y = E p x (C (b : K) * y) := by
    obtain ⟨P, hP⟩ := line q x 0 0 1
    obtain ⟨Q, hQ⟩ := line p x 0 0 (C (b : K))
    have eq : P = Q := by
      apply Polynomial.eq_of_infinite_eval_eq
      have inj : Function.Injective (fun n : ℕ => C (n : K) * x) :=
        fun _ _ h => Nat.cast_injective (C_injective (mul_right_cancel₀ hx h))
      apply (Set.infinite_range_of_injective inj).mono
      rintro _ ⟨n, rfl⟩
      change P.eval _ = Q.eval _
      rw [hP, hQ]
      simpa only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Nat.cast_mul, map_mul,
        mul_comm, mul_left_comm, mul_assoc] using atX x n
    have h := congrArg (fun r : Polynomial (Polynomial K) => r.eval y) eq
    simpa [hP, hQ, mul_comm] using h
  obtain ⟨P, hP⟩ := line q 0 X 1 0
  obtain ⟨Q, hQ⟩ := line p 0 (C (b : K) * X) 1 0
  have eq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : Polynomial K)) :=
      fun _ _ h => Nat.add_right_cancel (Nat.cast_injective h)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n, rfl⟩
    change P.eval _ = Q.eval _
    rw [hP, hQ]
    simpa using allY ((n + 1 : ℕ) : Polynomial K) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) X
  have he : E q (C (a : K) * X) X = E p (C (a : K) * X) (C (b : K) * X) := by
    have h := congrArg (fun r : Polynomial (Polynomial K) => r.eval (C (a : K) * X)) eq
    simpa [hP, hQ] using h
  change F a b (E p (C (a : K) * X) (C (b : K) * X))
  rw [← he]
  exact hq' a

end HodgeAtoms
