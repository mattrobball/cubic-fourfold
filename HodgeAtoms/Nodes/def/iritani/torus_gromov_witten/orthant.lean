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

/-- A single-valued specialization law on integral weights extends from the
nonnegative quadrant if it also has polynomial values on the rays obtained
by adding nonnegative multiples of the diagonal to any integral weight. -/
theorem torusGromovWitten_interpolation {K : Type*} [Field K] [CharZero K]
    (F : ℤ → ℤ → Polynomial K → Prop)
    (single : ∀ a b p q, F a b p → F a b q → p = q)
    (p : MvPolynomial Bool K)
    (positive : ∀ a b : ℕ, F a b (MvPolynomial.aeval
      (fun i : Bool => if i then C (a : K) * X else C (b : K) * X) p))
    (rays : ∀ a b : ℤ, ∃ q : MvPolynomial Bool K, ∀ n : ℕ, F (a + n) (b + n)
      (MvPolynomial.aeval (fun i : Bool => if i then X else C (n : K) * X) q)) :
    ∀ a b : ℤ, F a b (MvPolynomial.aeval
      (fun i : Bool => if i then C (a : K) * X else C (b : K) * X) p) := by
  have line (x y : Bool → Polynomial K) (r : MvPolynomial Bool K) :
      ∃ P : Polynomial (Polynomial K), ∀ n : ℕ, P.eval (n : Polynomial K) =
        MvPolynomial.aeval (fun i => x i + (n : Polynomial K) * y i) r := by
    induction r using MvPolynomial.induction_on with
    | C a => exact ⟨C (algebraMap K (Polynomial K) a), fun n => by rw [eval_C, MvPolynomial.aeval_C]⟩
    | add u v hu hv =>
      obtain ⟨U, hU⟩ := hu
      obtain ⟨V, hV⟩ := hv
      exact ⟨U + V, fun n => by rw [eval_add, hU, hV, map_add]⟩
    | mul_X u i hu =>
      obtain ⟨U, hU⟩ := hu
      exact ⟨U * (C (x i) + X * C (y i)), fun n => by
        rw [eval_mul, hU, eval_add, eval_C, eval_mul, eval_X, eval_C, map_mul, MvPolynomial.aeval_X]⟩
  intro a b
  obtain ⟨q, hq⟩ := rays a b
  obtain ⟨P, hP⟩ := line (fun i => if i then C (a : K) * X else C (b : K) * X) (fun _ => X) p
  obtain ⟨Q, hQ⟩ := line (fun i => if i then X else 0) (fun i => if i then 0 else X) q
  have hq' (n : ℕ) : F (a + n) (b + n) (Q.eval n) := by
    rw [hQ]
    convert hq n using 2
    congr 1
    funext i
    cases i <;> simp
  let N := a.natAbs + b.natAbs
  have he : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => ((n + N : ℕ) : Polynomial K)) :=
      fun _ _ h => Nat.add_right_cancel (Nat.cast_injective h)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n, rfl⟩
    let k := n + N
    have ha : ((a + k).toNat : ℤ) = a + k := by dsimp [k, N]; omega
    have hb : ((b + k).toNat : ℤ) = b + k := by dsimp [k, N]; omega
    apply single _ _ _ _ _ (hq' k)
    have hp := positive (a + k).toNat (b + k).toNat
    rw [ha, hb] at hp
    change F _ _ (P.eval k)
    rw [hP]
    have hcast (z : ℤ) (hz : ((z + k).toNat : ℤ) = z + k) :
        ((z + k).toNat : K) = (z : K) + k := by exact_mod_cast hz
    rw [hcast a ha, hcast b hb] at hp
    convert hp using 2
    congr 1
    funext i
    cases i <;> simp [add_mul]
  have h := hq' 0
  rw [← he, hP] at h
  simpa using h

end HodgeAtoms
