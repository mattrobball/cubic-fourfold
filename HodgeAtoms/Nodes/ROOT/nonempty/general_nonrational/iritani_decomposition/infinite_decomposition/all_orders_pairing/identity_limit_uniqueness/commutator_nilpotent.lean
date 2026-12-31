module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- Iterating the commutator with a nilpotent matrix `2 * m` times kills every
matrix, when the `m`-th power of the matrix is zero: in the binomial expansion
of `(left - right) ^ (2 * m)` every term has a factor `N ^ k` or `N ^ (2 * m - k)`
with exponent at least `m`. -/
theorem commutator_iterate_eq_zero_of_pow_eq_zero
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [CommRing L] {N : Matrix ι ι L} {m : ℕ} (hm : N ^ m = 0)
    (X : Matrix ι ι L) :
    (fun Y => N * Y - Y * N)^[2 * m] X = 0 := by
  let a : Module.End L (Matrix ι ι L) := LinearMap.mul L _ N
  let b : Module.End L (Matrix ι ι L) := (LinearMap.mul L _).flip N
  have ha : ∀ Y, a Y = N * Y := fun Y => LinearMap.mul_apply' N Y
  have hb : ∀ Y, b Y = Y * N :=
    fun Y => (LinearMap.flip_apply (LinearMap.mul L _) Y N).trans (LinearMap.mul_apply' Y N)
  have hpa : ∀ (k : ℕ) (Y : Matrix ι ι L), (a ^ k) Y = N ^ k * Y := by
    intro k
    induction k with
    | zero => intro Y; simp
    | succ k ih =>
      intro Y
      calc (a ^ (k + 1)) Y = (a ^ k) (a Y) := by rw [pow_succ, Module.End.mul_apply]
        _ = N ^ k * (N * Y) := by rw [ih, ha]
        _ = N ^ (k + 1) * Y := by rw [pow_succ, Matrix.mul_assoc]
  have hpb : ∀ (k : ℕ) (Y : Matrix ι ι L), (b ^ k) Y = Y * N ^ k := by
    intro k
    induction k with
    | zero => intro Y; simp
    | succ k ih =>
      intro Y
      calc (b ^ (k + 1)) Y = (b ^ k) (b Y) := by rw [pow_succ, Module.End.mul_apply]
        _ = (Y * N) * N ^ k := by rw [ih, hb]
        _ = Y * N ^ (k + 1) := by rw [pow_succ', Matrix.mul_assoc]
  have hpow0 : ∀ {e : ℕ}, m ≤ e → N ^ e = 0 := by
    intro e he
    obtain ⟨t, rfl⟩ : ∃ t, e = m + t := ⟨e - m, by omega⟩
    rw [pow_add, hm, zero_mul]
  have hcomm : Commute a (-b) := by
    show a * (-b) = (-b) * a
    ext Y
    simp only [Module.End.mul_apply, LinearMap.neg_apply, ha, hb, Matrix.mul_assoc, mul_neg]
  have hnegpow : ∀ (e : ℕ) (Y : Matrix ι ι L),
      ((-b) ^ e) Y = (b ^ e) Y ∨ ((-b) ^ e) Y = -((b ^ e) Y) := by
    intro e
    induction e with
    | zero => intro Y; left; simp
    | succ e ih =>
      intro Y
      have h1 : ((-b) ^ (e + 1)) Y = (-b) (((-b) ^ e) Y) := by
        rw [pow_succ', Module.End.mul_apply]
      have h2 : (b ^ (e + 1)) Y = b ((b ^ e) Y) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [h1, h2]
      rcases ih Y with h | h
      · right; rw [h, LinearMap.neg_apply]
      · left; rw [h]; simp only [LinearMap.neg_apply, map_neg, neg_neg]
  have hT : ((a + -b) ^ (2 * m)) X = 0 := by
    rw [hcomm.add_pow, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : m ≤ k
    · simp only [Module.End.mul_apply]
      rw [hpa k, hpow0 hk, Matrix.zero_mul]
    · have hk' : m ≤ 2 * m - k := by omega
      simp only [Module.End.mul_apply]
      rcases hnegpow (2 * m - k) (((2 * m).choose k : Module.End L (Matrix ι ι L)) X) with h | h
      · rw [h, hpb, hpow0 hk']; simp
      · rw [h, hpb, hpow0 hk']; simp
  have hfun : ⇑(a + -b) = (fun Y => N * Y - Y * N) := by
    funext Y
    simp only [LinearMap.add_apply, LinearMap.neg_apply, ha, hb, sub_eq_add_neg]
  rw [← hfun, ← pow_apply_eq_iterate]
  exact hT

/-- If `c • X` plus the commutator with a nilpotent `N` is zero and `c ≠ 0` in a
domain, then `X = 0`: iterating the commutator `2 * m` times, where `N ^ m = 0`,
gives `c ^ (2 * m) • X = 0`. -/
theorem eq_zero_of_smul_add_commutator
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [CommRing L] [NoZeroDivisors L] [Nontrivial L]
    {N : Matrix ι ι L} (hN : IsNilpotent N) {c : L} (hc : c ≠ 0) {X : Matrix ι ι L}
    (h : c • X + (N * X - X * N) = 0) : X = 0 := by
  obtain ⟨m, hm⟩ := hN
  have hfadd : ∀ Y Z : Matrix ι ι L,
      N * (Y + Z) - (Y + Z) * N = (N * Y - Y * N) + (N * Z - Z * N) := by
    intro Y Z
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  have hfsmul : ∀ (s : L) (Y : Matrix ι ι L),
      N * (s • Y) - (s • Y) * N = s • (N * Y - Y * N) := by
    intro s Y
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have hf0 : N * (0 : Matrix ι ι L) - (0 : Matrix ι ι L) * N = 0 := by simp
  have hkey : ∀ (j : ℕ) (Y : Matrix ι ι L), c • Y + (N * Y - Y * N) = 0 →
      c • ((fun W => N * W - W * N)^[j] Y) + ((fun W => N * W - W * N)^[j + 1]) Y = 0 := by
    intro j
    induction j with
    | zero =>
      intro Y hY
      simpa [Function.iterate_succ_apply'] using hY
    | succ j ih =>
      intro Y hY
      have hYf : c • (N * Y - Y * N) +
          (N * (N * Y - Y * N) - (N * Y - Y * N) * N) = 0 := by
        have h0 := congrArg (fun W => N * W - W * N) hY
        rw [hfadd, hfsmul, hf0] at h0
        exact h0
      have hstep := ih (N * Y - Y * N) hYf
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact hstep
  have hpow : ∀ j, (c ^ j) • X = ((fun W => N * W - W * N)^[j]) X ∨
      (c ^ j) • X = -(((fun W => N * W - W * N)^[j]) X) := by
    intro j
    induction j with
    | zero => left; simp
    | succ j ih =>
      have hstep : (c ^ (j + 1)) • X = c • ((c ^ j) • X) := by rw [pow_succ', smul_smul]
      have hcmul : c • ((fun W => N * W - W * N)^[j] X) =
          -(((fun W => N * W - W * N)^[j + 1]) X) :=
        eq_neg_of_add_eq_zero_left (hkey j X h)
      rcases ih with ih | ih
      · right; rw [hstep, ih, hcmul]
      · left; rw [hstep, ih, smul_neg, hcmul, neg_neg]
  have hfin := hpow (2 * m)
  rw [commutator_iterate_eq_zero_of_pow_eq_zero hm X] at hfin
  have hX0 : (c ^ (2 * m)) • X = 0 := by
    rcases hfin with hh | hh
    · exact hh
    · simpa using hh
  ext a b
  have hab := Matrix.ext_iff.mpr hX0 a b
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab
  show X a b = 0
  exact (mul_eq_zero.mp hab).resolve_left (pow_ne_zero _ hc)

end HodgeAtoms
