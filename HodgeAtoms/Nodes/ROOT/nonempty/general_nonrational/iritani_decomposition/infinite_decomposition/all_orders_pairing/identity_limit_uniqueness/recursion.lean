module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Nilpotent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.commutator_nilpotent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

public section

namespace HodgeAtoms

/-- The recursion of Iritani's equation `(*_n)` (qcoh_monoidal.tex, proof of the
decomposition theorem): matrices `F n` over a domain `R` of characteristic zero,
with `F 0 = 1`, diagonal `D = diagonal δ`, nilpotent `N 0` commuting with `D`, a
nonzero scalar `c0`, and for every `n`
`[D, F (n+1)] + ((n * c0) • F n + [N 0, F n]) + ∑_{k=1}^n [N k, F (n-k)] = 0`
have `F n = 0` for `n ≥ 1`. The proof is by induction: the equation at `n - 1`
gives `[D, F n] = 0`, applying `[D, ·]` to the equation at `n` and using
`[D, N 0] = 0` and `ker [D, ·]^2 = ker [D, ·]` for diagonal `D` gives
`(n * c0 + [N 0, ·]) F n = 0`, and nilpotence of `N 0` finishes. -/
theorem identityLimitRecursion
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    [CharZero R]
    (δ : ι → R) (c0 : R) (hc0 : c0 ≠ 0)
    (N : ℕ → Matrix ι ι R) (hN0 : IsNilpotent (N 0))
    (hDN : Matrix.diagonal δ * N 0 = N 0 * Matrix.diagonal δ)
    (F : ℕ → Matrix ι ι R) (hF0 : F 0 = 1)
    (hrec : ∀ n, (Matrix.diagonal δ * F (n + 1) - F (n + 1) * Matrix.diagonal δ)
      + (((n : R) * c0) • F n + (N 0 * F n - F n * N 0))
      + ∑ k ∈ Finset.Icc 1 n, (N k * F (n - k) - F (n - k) * N k) = 0) :
    ∀ n, 1 ≤ n → F n = 0 := by
  set D := Matrix.diagonal δ with hDdef
  have hadD_entry : ∀ (X : Matrix ι ι R) (a b : ι),
      (D * X - X * D) a b = (δ a - δ b) * X a b := by
    intro X a b
    rw [hDdef]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hadD_add : ∀ X Y : Matrix ι ι R,
      (D * (X + Y) - (X + Y) * D) = (D * X - X * D) + (D * Y - Y * D) := by
    intro X Y
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  have hadD_smul : ∀ (s : R) (X : Matrix ι ι R),
      (D * (s • X) - (s • X) * D) = s • (D * X - X * D) := by
    intro s X
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have hadD_eq_zero_of_sq : ∀ X : Matrix ι ι R,
      (D * (D * X - X * D) - (D * X - X * D) * D) = 0 → (D * X - X * D) = 0 := by
    intro X hX
    ext a b
    have hab := Matrix.ext_iff.mpr hX a b
    rw [hadD_entry, hadD_entry] at hab
    simp only [Matrix.zero_apply] at hab
    have h2 : ((δ a - δ b) * (δ a - δ b)) * X a b = 0 := by
      rwa [← mul_assoc] at hab
    rw [hadD_entry]
    simp only [Matrix.zero_apply]
    rcases mul_eq_zero.mp h2 with hsq | hXab
    · rcases mul_eq_zero.mp hsq with h' | h' <;> simp [h']
    · rw [hXab]; exact mul_zero _
  have hcomm_ad : ∀ X : Matrix ι ι R,
      (D * (N 0 * X - X * N 0) - (N 0 * X - X * N 0) * D) =
        (N 0 * (D * X - X * D) - (D * X - X * D) * N 0) := by
    intro X
    have e1 : (D * (N 0 * X - X * N 0) - (N 0 * X - X * N 0) * D) =
        (D * N 0) * X - D * X * N 0 - N 0 * X * D + X * (N 0 * D) := by
      noncomm_ring
    have e2 : (N 0 * (D * X - X * D) - (D * X - X * D) * N 0) =
        (N 0 * D) * X - N 0 * X * D - D * X * N 0 + X * (D * N 0) := by
      noncomm_ring
    rw [e1, e2, hDN]
    abel
  have hsum : ∀ (m : ℕ), 1 ≤ m → (∀ j, j + 1 < m → F (j + 1) = 0) →
      ∀ k ∈ Finset.Icc 1 m, (N k * F (m - k) - F (m - k) * N k) = 0 := by
    intro m hm hIH k hk
    rw [Finset.mem_Icc] at hk
    by_cases hmk : m - k = 0
    · rw [hmk, hF0]; simp
    · have hpos : 0 < m - k := Nat.pos_of_ne_zero hmk
      have hidx : m - k = (m - k - 1) + 1 := by omega
      have hlt : (m - k - 1) + 1 < m := by omega
      rw [hidx, hIH (m - k - 1) hlt]; simp
  have stepB : ∀ m, 1 ≤ m → (D * F m - F m * D) = 0 →
      (∀ k ∈ Finset.Icc 1 m, (N k * F (m - k) - F (m - k) * N k) = 0) → F m = 0 := by
    intro m hm hadDFm hsum0
    have eq := hrec m
    rw [Finset.sum_eq_zero hsum0, add_zero] at eq
    have eq2 : (D * (D * F (m + 1) - F (m + 1) * D) -
        (D * F (m + 1) - F (m + 1) * D) * D) = 0 := by
      have h2 := congrArg (fun Y => D * Y - Y * D) eq
      simp only [hadD_add, hadD_smul, hcomm_ad, hadDFm, Matrix.mul_zero, Matrix.zero_mul,
        sub_self, smul_zero, add_zero] at h2
      exact h2
    have hadDF1 := hadD_eq_zero_of_sq _ eq2
    rw [hadDF1, zero_add] at eq
    exact eq_zero_of_smul_add_commutator hN0
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc0) eq
  have stepA : ∀ n, (∀ j ≤ n, F (j + 1) = 0) → (D * F (n + 2) - F (n + 2) * D) = 0 := by
    intro n ih
    have eq := hrec (n + 1)
    have hFn1 : F (n + 1) = 0 := ih n le_rfl
    have hsum0 : ∑ k ∈ Finset.Icc 1 (n + 1), (N k * F (n + 1 - k) - F (n + 1 - k) * N k) = 0 :=
      Finset.sum_eq_zero (hsum (n + 1) (by omega) (fun j hj => ih j (by omega)))
    rw [hFn1, hsum0] at eq
    simpa using eq
  have key : ∀ n, ∀ k ≤ n, F (k + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      refine stepB 1 le_rfl ?_ ?_
      · have eq0 := hrec 0
        have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
        rw [hIcc, hF0] at eq0
        simpa using eq0
      · exact hsum 1 le_rfl (fun j hj => absurd hj (by omega))
    | succ n ih =>
      intro k hk
      by_cases hkk : k = n + 1
      · subst hkk
        refine stepB (n + 2) (by omega) ?_ ?_
        · exact stepA n ih
        · exact hsum (n + 2) (by omega) (fun j hj => ih j (by omega))
      · exact ih k (by omega)
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact key k k le_rfl

end HodgeAtoms
