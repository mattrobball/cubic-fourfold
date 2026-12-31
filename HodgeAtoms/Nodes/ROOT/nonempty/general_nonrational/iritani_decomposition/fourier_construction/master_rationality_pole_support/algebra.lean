module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic

public noncomputable section

namespace HodgeAtoms

/-- A monic recurrence clears the series `u + ∑ g k z^(-k-1)` to a polynomial. -/
theorem recurrence_clears {A H : Type*} [CommRing A] [Ring H] [Module A H]
    (P : Polynomial A) (u : H) (g : ℕ → H)
    (h : ∀ k : ℕ, P.sum (fun j c => c • g (k + j)) = 0) :
    ∃ p : Polynomial H, ∀ i : ℤ,
      P.sum (fun j c => c • (fun i : ℤ =>
        if i = 0 then u else if i < 0 then g ((-i).toNat - 1) else 0) (i - (j : ℤ))) =
        if 0 ≤ i then p.coeff i.toNat else 0 := by
  classical
  set a : ℤ → H := fun i =>
    if i = 0 then u else if i < 0 then g ((-i).toNat - 1) else 0 with ha
  refine ⟨∑ n ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial n (P.sum fun j c => c • a ((n : ℤ) - (j : ℤ))), fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [ite_eq_left hi]
    rw [Int.toNat_natCast]
    rw [← Polynomial.lcoeff_apply n (∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial m (P.sum fun j c => c • a ((m : ℤ) - (j : ℤ))))]
    rw [map_sum (Polynomial.lcoeff H n)]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hn
    · rfl
    · rw [Polynomial.sum_def]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Polynomial.le_natDegree_of_mem_supp j hj
      have h1 : ¬ ((n : ℤ) - (j : ℤ) = 0) := by omega
      have h2 : ¬ ((n : ℤ) - (j : ℤ) < 0) := by omega
      simp [ha, h1, h2]
  · rw [ite_eq_right hi]
    have hk := h ((-i).toNat - 1)
    rw [← hk, Polynomial.sum_def, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ¬ (i - (j : ℤ) = 0) := by omega
    have h2 : i - (j : ℤ) < 0 := by omega
    have h3 : (-(i - (j : ℤ))).toNat - 1 = (-i).toNat - 1 + j := by omega
    simp only [ha, h1, h2, ite_true, ite_false, h3]

/-- Removing a nilpotent class from a linear factor costs only a higher power. -/
theorem sub_nilpotent_pow_dvd {R : Type*} [CommRing R] (x d : R) (m e : ℕ) (hd : d ^ m = 0) :
    (x - d) ^ e ∣ x ^ (e + m) := by
  have hx : x = (x - d) + d := by ring
  conv_rhs => rw [hx, add_pow]
  refine Finset.dvd_sum fun i hi => ?_
  by_cases hie : e ≤ i
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ hie) _) _
  · have : d ^ (e + m - i) = 0 := pow_eq_zero_of_le (by omega) hd
    simp [this]

/-- If the linear factor `λ + k z` divides a product of powers of `λ + k' z` and a
power of `z`, with `k > 0` and `0 ∉ K`, then `k ∈ K`. -/
theorem linear_dvd_prod (K : Finset ℕ) (e1 : ℕ) (N : ℕ → ℕ) (k : ℕ)
    (_h0 : 0 ∉ K) (_hk0 : 0 < k)
    (h : (MvPolynomial.X true + (k : ℂ) • MvPolynomial.X false :
        MvPolynomial Bool ℂ) ∣
      (MvPolynomial.X false) ^ e1 *
        ∏ k' ∈ K, (MvPolynomial.X true + (k' : ℂ) • MvPolynomial.X false) ^ (N k')) :
    k ∈ K := by
  by_contra hk
  obtain ⟨q, hq⟩ := h
  let ev : MvPolynomial Bool ℂ →+* ℂ :=
    MvPolynomial.eval (fun b : Bool => if b then -(k : ℂ) else (1 : ℂ))
  have hleft : ev (MvPolynomial.X true + (k : ℂ) • MvPolynomial.X false :
      MvPolynomial Bool ℂ) = 0 := by
    simp [ev, MvPolynomial.smul_eq_C_mul]
  have hfac : ∀ k' : ℕ, ev (MvPolynomial.X true + (k' : ℂ) • MvPolynomial.X false :
      MvPolynomial Bool ℂ) = (k' : ℂ) - (k : ℂ) := by
    intro k'
    simp [ev, MvPolynomial.smul_eq_C_mul]
    ring
  have hright : ev ((MvPolynomial.X false) ^ e1 *
      ∏ k' ∈ K, (MvPolynomial.X true + (k' : ℂ) • MvPolynomial.X false) ^ (N k')) ≠ 0 := by
    rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.mpr ?_)
    · simp [ev]
    · intro k' hk'
      rw [map_pow, hfac k']
      refine pow_ne_zero _ ?_
      have hk'ne : k' ≠ k := fun h' => hk (h' ▸ hk')
      exact sub_ne_zero.mpr (Nat.cast_injective.ne hk'ne)
  have hzero : ev ((MvPolynomial.X false) ^ e1 *
      ∏ k' ∈ K, (MvPolynomial.X true + (k' : ℂ) • MvPolynomial.X false) ^ (N k')) = 0 := by
    rw [hq, map_mul, hleft, zero_mul]
  exact hright hzero

/-- The `λ - k z` version of `linear_dvd_prod`. -/
theorem linear_dvd_prod_sub (K : Finset ℕ) (e1 : ℕ) (N : ℕ → ℕ) (k : ℕ)
    (_h0 : 0 ∉ K) (_hk0 : 0 < k)
    (h : (MvPolynomial.X true - (k : ℂ) • MvPolynomial.X false :
        MvPolynomial Bool ℂ) ∣
      (MvPolynomial.X false) ^ e1 *
        ∏ k' ∈ K, (MvPolynomial.X true - (k' : ℂ) • MvPolynomial.X false) ^ (N k')) :
    k ∈ K := by
  by_contra hk
  obtain ⟨q, hq⟩ := h
  let ev : MvPolynomial Bool ℂ →+* ℂ :=
    MvPolynomial.eval (fun b : Bool => if b then (k : ℂ) else (1 : ℂ))
  have hleft : ev (MvPolynomial.X true - (k : ℂ) • MvPolynomial.X false :
      MvPolynomial Bool ℂ) = 0 := by
    simp [ev, MvPolynomial.smul_eq_C_mul]
  have hfac : ∀ k' : ℕ, ev (MvPolynomial.X true - (k' : ℂ) • MvPolynomial.X false :
      MvPolynomial Bool ℂ) = (k : ℂ) - (k' : ℂ) := by
    intro k'
    simp [ev, MvPolynomial.smul_eq_C_mul]
  have hright : ev ((MvPolynomial.X false) ^ e1 *
      ∏ k' ∈ K, (MvPolynomial.X true - (k' : ℂ) • MvPolynomial.X false) ^ (N k')) ≠ 0 := by
    rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.mpr ?_)
    · simp [ev]
    · intro k' hk'
      rw [map_pow, hfac k']
      refine pow_ne_zero _ ?_
      have hk'ne : k' ≠ k := fun h' => hk (h' ▸ hk')
      exact sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hk'ne))
  have hzero : ev ((MvPolynomial.X false) ^ e1 *
      ∏ k' ∈ K, (MvPolynomial.X true - (k' : ℂ) • MvPolynomial.X false) ^ (N k')) = 0 := by
    rw [hq, map_mul, hleft, zero_mul]
  exact hright hzero

/-- A product of factors `z - wᵢ λ` is not divisible by `λ`. -/
theorem not_X_true_dvd_prod {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    ¬ MvPolynomial.X true ∣
      ∏ i ∈ s, (MvPolynomial.X false - MvPolynomial.C (w i) * MvPolynomial.X true) := by
  intro h
  obtain ⟨q, hq⟩ := h
  let ev : MvPolynomial Bool ℂ →+* ℂ :=
    MvPolynomial.eval (fun b : Bool => if b then (0 : ℂ) else (1 : ℂ))
  have he := congrArg ev hq
  simp [ev, map_prod] at he

/-- The linear factor `λ + k z` is nonzero and homogeneous of degree one. -/
theorem linear_factor_mem_homogeneousSubmonoid (k : ℂ) :
    (MvPolynomial.X true + k • MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
  have hmem : (MvPolynomial.X true + k • MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
    refine ⟨?_, 1, ?_⟩
    · intro h
      have h1 := congrArg (MvPolynomial.eval
        (fun b : Bool => if b then (1 : ℂ) else 0)) h
      simp [MvPolynomial.smul_eq_C_mul] at h1
    · rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X (R := ℂ) (σ := Bool) (i := true)).add
        (MvPolynomial.isHomogeneous_C_mul_X k false)
  exact Submonoid.subset_closure hmem

/-- The linear factor `λ - k z` is nonzero and homogeneous of degree one. -/
theorem linear_factor_sub_mem_homogeneousSubmonoid (k : ℂ) :
    (MvPolynomial.X true - k • MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
  have hmem : (MvPolynomial.X true - k • MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
    refine ⟨?_, 1, ?_⟩
    · intro h
      have h1 := congrArg (MvPolynomial.eval
        (fun b : Bool => if b then (1 : ℂ) else 0)) h
      simp [MvPolynomial.smul_eq_C_mul] at h1
    · rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X (R := ℂ) (σ := Bool) (i := true)).sub
        (MvPolynomial.isHomogeneous_C_mul_X k false)
  exact Submonoid.subset_closure hmem

/-- The variable `z` is nonzero and homogeneous of degree one. -/
theorem X_false_mem_homogeneousSubmonoid :
    (MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
  have hmem : (MvPolynomial.X false : MvPolynomial Bool ℂ) ∈
      {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
    refine ⟨?_, 1, MvPolynomial.isHomogeneous_X (R := ℂ) (σ := Bool) (i := false)⟩
    intro h
    have h1 := congrArg (MvPolynomial.eval
      (fun b : Bool => if b then (0 : ℂ) else 1)) h
    simp at h1
  exact Submonoid.subset_closure hmem

/-- A denominator of the form `z^e1 ∏ (λ + k' z)^(N k')` is nonzero and homogeneous. -/
theorem denominator_mem_homogeneousSubmonoid (K : Finset ℕ) (e1 : ℕ) (N : ℕ → ℕ) :
    (MvPolynomial.X false ^ e1 *
      ∏ k' ∈ K, (MvPolynomial.X true + (k' : ℂ) • MvPolynomial.X false) ^ (N k') :
        MvPolynomial Bool ℂ) ∈
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
  refine Submonoid.mul_mem _
    (Submonoid.pow_mem _ X_false_mem_homogeneousSubmonoid e1) ?_
  exact Submonoid.prod_mem _ fun k' _ =>
    Submonoid.pow_mem _ (linear_factor_mem_homogeneousSubmonoid (k' : ℂ)) (N k')

/-- The `λ - k' z` version of `denominator_mem_homogeneousSubmonoid`. -/
theorem denominator_sub_mem_homogeneousSubmonoid (K : Finset ℕ) (e1 : ℕ) (N : ℕ → ℕ) :
    (MvPolynomial.X false ^ e1 *
      ∏ k' ∈ K, (MvPolynomial.X true - (k' : ℂ) • MvPolynomial.X false) ^ (N k') :
        MvPolynomial Bool ℂ) ∈
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} := by
  refine Submonoid.mul_mem _
    (Submonoid.pow_mem _ X_false_mem_homogeneousSubmonoid e1) ?_
  exact Submonoid.prod_mem _ fun k' _ =>
    Submonoid.pow_mem _ (linear_factor_sub_mem_homogeneousSubmonoid (k' : ℂ)) (N k')

end HodgeAtoms
