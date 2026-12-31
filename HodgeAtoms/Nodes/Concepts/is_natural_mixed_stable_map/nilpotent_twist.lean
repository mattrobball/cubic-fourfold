module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Ideal.Quotient.Basic

public section

namespace HodgeAtoms

/-- A unit-valued function differing from one by a nilpotent Laurent polynomial
on each orbit gives an invertible rescaling. No invariant affine chart is needed. -/
theorem bijective_smul_inv_of_nilpotent_orbit {R X : Type*} [CommRing R] [MulAction Rˣ X]
    (g : X → Rˣ)
    (hg : ∀ x, ∃ p : LaurentPolynomial R, IsNilpotent p ∧
      ∀ u : Rˣ, (g (u • x) : R) - 1 = LaurentPolynomial.eval₂ (RingHom.id R) u p) :
    Function.Bijective (fun x => (g x)⁻¹ • x) := by
  -- To invert the twist at x, solve u = g(u • x) by successive approximation.
  have fixed (x : X) : ∃! u : Rˣ, g (u • x) = u := by
    obtain ⟨p, hp, he⟩ := hg x
    obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
    have hnil : IsNilpotent q := by
      obtain ⟨k, hk⟩ := (Commute.all p (LaurentPolynomial.T (n : ℤ))).isNilpotent_mul_right hp
      refine ⟨k, Polynomial.toLaurent_injective ?_⟩
      rw [map_pow, hq, hk, map_zero]
    let s := Finset.range (q.natDegree + 1)
    let I := Ideal.span (q.coeff '' (s : Set ℕ))
    have hfg : I.FG := Submodule.fg_span (s.finite_toSet.image q.coeff)
    have hI : IsNilpotent I := by
      apply hfg.isNilpotent_iff_le_nilradical.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i, _, rfl⟩
      exact mem_nilradical.mpr (Polynomial.isNilpotent_iff.mp hnil i)
    let F : Rˣ → Rˣ := fun u => g (u • x)
    have expansion (u : Rˣ) : (F u : R) - 1 =
        ∑ i ∈ s, q.coeff i * ((u : R) ^ i * (↑u⁻¹ : R) ^ n) := by
      have heval : q.eval (u : R) = ((F u : R) - 1) * (u : R) ^ n := by
        change Polynomial.eval₂ (RingHom.id R) (u : R) q = (↑(g (u • x)) - 1) * (u : R) ^ n
        rw [← LaurentPolynomial.eval₂_toLaurent (RingHom.id R) u, hq, map_mul,
          LaurentPolynomial.eval₂_T_n, he]
      calc
        _ = q.eval (u : R) * (↑u⁻¹ : R) ^ n := by
          rw [heval, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
        _ = _ := by simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc, s]
    have step (k : ℕ) (u v : Rˣ) (h : (u : R) - v ∈ I ^ k) :
        (F u : R) - F v ∈ I ^ (k + 1) := by
      let π := Ideal.Quotient.mk (I ^ k)
      have hu : Units.map π.toMonoidHom u = Units.map π.toMonoidHom v :=
        Units.ext (Ideal.Quotient.eq.mpr h)
      have huv : π (u : R) = π (v : R) := Ideal.Quotient.eq.mpr h
      have hi : π (↑u⁻¹ : R) = π (↑v⁻¹ : R) :=
        congrArg (fun z => (z⁻¹).val) hu
      rw [← sub_sub_sub_cancel_right (F u : R) (F v : R) 1, expansion, expansion,
        ← Finset.sum_sub_distrib, pow_succ']
      refine Ideal.sum_mem _ fun i his => ?_
      rw [← mul_sub]
      refine Ideal.mul_mem_mul (show q.coeff i ∈ I from Ideal.subset_span ⟨i, his, rfl⟩) ?_
      apply Ideal.Quotient.eq.mp
      change π _ = π _
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, huv, hi]
    obtain ⟨N, hN⟩ := hI
    have finish (u v : Rˣ) (h : (u : R) - v ∈ I ^ N) : u = v := by
      rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at h
      exact Units.ext h
    have approx (k : ℕ) : ∃ u : Rˣ, (F u : R) - u ∈ I ^ k := by
      induction k with
      | zero => exact ⟨1, by simp⟩
      | succ k ih =>
        obtain ⟨u, hu⟩ := ih
        exact ⟨F u, step k (F u) u hu⟩
    obtain ⟨u, hu⟩ := approx N
    have hfu := finish (F u) u hu
    refine ⟨u, hfu, fun v (hv : F v = v) => finish v u ?_⟩
    suffices h : ∀ k : ℕ, (v : R) - u ∈ I ^ k from h N
    intro k
    induction k with
    | zero => simp
    | succ k ih => simpa only [hv, hfu] using step k v u ih
  constructor
  · intro x y h
    change (g x)⁻¹ • x = (g y)⁻¹ • y at h
    obtain ⟨u, _, hu⟩ := fixed ((g x)⁻¹ • x)
    have hx : g (g x • (g x)⁻¹ • x) = g x := congrArg g (smul_inv_smul (g x) x)
    have hy : g (g y • (g x)⁻¹ • x) = g y := by rw [h, smul_inv_smul]
    have heq := (hu (g x) hx).trans (hu (g y) hy).symm
    rw [heq] at h
    simpa only [smul_inv_smul] using congrArg (fun z => g y • z) h
  · intro x
    obtain ⟨u, hu, _⟩ := fixed x
    refine ⟨u • x, ?_⟩
    change (g (u • x))⁻¹ • u • x = x
    rw [hu, inv_smul_smul]

end HodgeAtoms
