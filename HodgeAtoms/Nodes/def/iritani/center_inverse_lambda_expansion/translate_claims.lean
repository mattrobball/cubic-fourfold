module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate_series
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod

public section

namespace HodgeAtoms

/-- The constant coefficient of a polynomial times `X - z` is minus the
constant coefficient times `z`. -/
theorem coeff_zero_mul_X_sub_C {A : Type*} [Ring A] (z : A) (s : Polynomial A) :
    (s * (Polynomial.X - Polynomial.C z)).coeff 0 = -(s.coeff 0 * z) := by
  have hcc : ((Polynomial.X - Polynomial.C (z)) :
      Polynomial (A)).coeff 0 =
      -z := by
    simp [Polynomial.coeff_sub]
  rw [Polynomial.coeff_mul]
  simp only [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
  rw [hcc]
  exact mul_neg (s.coeff 0) (z)

/-- Multiplying a polynomial by `X` shifts its coefficient sum by one. -/
theorem sum_mul_X_eq {A : Type*} [Ring A] (r : Polynomial A)
    (u : ℤ → A) (n : ℤ) :
    (r * Polynomial.X).sum (fun k b => b * u (n + (k : ℤ))) =
      r.sum (fun k b => b * u (n + 1 + (k : ℤ))) := by
  have hcX0 : ∀ r : Polynomial (A),
      (r * Polynomial.X).coeff 0 = 0 := by
    intro r
    simp [Polynomial.coeff_mul]
  have hlt1 : (r * Polynomial.X).natDegree < r.natDegree + 2 := by
    have h1 := Polynomial.natDegree_mul_le (p := r) (q := Polynomial.X)
    have h2 := Polynomial.natDegree_X_le (R := A)
    omega
  have hlt2 : r.natDegree < r.natDegree + 2 := by omega
  rw [Polynomial.sum_over_range' (f := fun k b => b * u (n + (k : ℤ))) _
      (fun k => by simp) _ hlt1,
    Polynomial.sum_over_range' (f := fun k b => b * u (n + 1 + (k : ℤ))) _
      (fun k => by simp) _ hlt2,
    show r.natDegree + 2 = (r.natDegree + 1) + 1 by omega]
  have hL : (∑ k ∈ Finset.range (r.natDegree + 1 + 1),
        (r * Polynomial.X).coeff k * u (n + (k : ℤ))) =
      ∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k * u (n + 1 + (k : ℤ)) := by
    rw [Finset.sum_range_succ']
    have hterm : ∀ k : ℕ, (r * Polynomial.X).coeff (k + 1) * u (n + ((k + 1 : ℕ) : ℤ)) =
        r.coeff k * u (n + 1 + (k : ℤ)) := by
      intro k
      rw [Polynomial.coeff_mul_X, show n + ((k + 1 : ℕ) : ℤ) = n + 1 + (k : ℤ) by
        push_cast; ring]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), hcX0]
    simp
  have hR : (∑ k ∈ Finset.range (r.natDegree + 1 + 1), r.coeff k * u (n + 1 + (k : ℤ))) =
      ∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k * u (n + 1 + (k : ℤ)) := by
    rw [Finset.sum_range_succ]
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
  rw [hL, hR]

/-- Multiplying by `X - z` shifts the coefficient sum and subtracts `z` times
the unshifted sum. -/
theorem sum_mul_X_sub_C_eq {A : Type*} [Ring A] (z : A) (r : Polynomial A)
    (u : ℤ → A) (n : ℤ) :
    (r * (Polynomial.X - Polynomial.C z)).sum (fun k b => b * u (n + (k : ℤ))) =
      r.sum (fun k b => b * u (n + 1 + (k : ℤ))) -
        r.sum (fun k b => b * (z * u (n + (k : ℤ)))) := by
  have hcX0 : ∀ r : Polynomial (A),
      (r * Polynomial.X).coeff 0 = 0 := by
    intro r
    simp [Polynomial.coeff_mul]
  have hdeg1 : ((Polynomial.X - Polynomial.C (z)) :
      Polynomial (A)).natDegree ≤ 1 := by
    have hXle := Polynomial.natDegree_X_le
      (R := A)
    have hCle : (Polynomial.C (z)).natDegree = 0 :=
      Polynomial.natDegree_C (R := A)
        (z)
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    omega
  have hlt1 : (r * (Polynomial.X - Polynomial.C (z))).natDegree <
      r.natDegree + 2 := by
    have h1 := Polynomial.natDegree_mul_le
      (p := r) (q := Polynomial.X - Polynomial.C (z))
    omega
  have hlt2 : r.natDegree < r.natDegree + 2 := by omega
  rw [Polynomial.sum_over_range' (f := fun k b => b * u (n + (k : ℤ))) _
      (fun k => by simp) _ hlt1,
    Polynomial.sum_over_range' (f := fun k b => b * u (n + 1 + (k : ℤ))) _
      (fun k => by simp) _ hlt2,
    Polynomial.sum_over_range'
      (f := fun k b => b * (z * u (n + (k : ℤ)))) _
      (fun k => by simp) _ hlt2,
    show r.natDegree + 2 = (r.natDegree + 1) + 1 by omega]
  have hL : (∑ k ∈ Finset.range (r.natDegree + 1 + 1),
        (r * (Polynomial.X - Polynomial.C (z))).coeff k *
          u (n + (k : ℤ))) =
      (∑ k ∈ Finset.range (r.natDegree + 1),
        (r.coeff k - r.coeff (k + 1) * z) *
          u (n + ((k + 1 : ℕ) : ℤ))) +
        -((r.coeff 0 * z) * u n) := by
    rw [Finset.sum_range_succ']
    have hterm : ∀ k : ℕ,
        (r * (Polynomial.X - Polynomial.C (z))).coeff (k + 1) *
            u (n + ((k + 1 : ℕ) : ℤ)) =
          (r.coeff k - r.coeff (k + 1) * z) *
            u (n + ((k + 1 : ℕ) : ℤ)) := by
      intro k
      rw [Polynomial.coeff_mul_X_sub_C]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), coeff_zero_mul_X_sub_C]
    simp only [Nat.cast_zero, add_zero]
    congr 1
    exact neg_mul (r.coeff 0 * z) (u n)
  have hR2 : (∑ k ∈ Finset.range (r.natDegree + 1 + 1),
        r.coeff k * (z * u (n + (k : ℤ)))) =
      (∑ k ∈ Finset.range (r.natDegree + 1),
        (r.coeff (k + 1) * z) * u (n + ((k + 1 : ℕ) : ℤ))) +
        (r.coeff 0 * z) * u n := by
    rw [Finset.sum_range_succ']
    have hterm : ∀ k : ℕ,
        r.coeff (k + 1) * (z * u (n + ((k + 1 : ℕ) : ℤ))) =
          (r.coeff (k + 1) * z) * u (n + ((k + 1 : ℕ) : ℤ)) := by
      intro k
      rw [mul_assoc]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    simp [mul_assoc]
  have hR1 : (∑ k ∈ Finset.range (r.natDegree + 1 + 1), r.coeff k * u (n + 1 + (k : ℤ))) =
      ∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k * u (n + 1 + (k : ℤ)) := by
    rw [Finset.sum_range_succ]
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
  rw [hL, hR1, hR2]
  have hsplit : (∑ k ∈ Finset.range (r.natDegree + 1),
        (r.coeff k - r.coeff (k + 1) * z) *
          u (n + ((k + 1 : ℕ) : ℤ))) =
      (∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k * u (n + 1 + (k : ℤ))) -
        (∑ k ∈ Finset.range (r.natDegree + 1),
          (r.coeff (k + 1) * z) * u (n + ((k + 1 : ℕ) : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [sub_mul, show n + ((k + 1 : ℕ) : ℤ) = n + 1 + (k : ℤ) by push_cast; ring]
  rw [hsplit]
  abel

/-- A central element pulls out of a coefficient sum. -/
theorem sum_z_mul_eq {A : Type*} [Ring A] {z : A} (hz : ∀ a : A, z * a = a * z)
    (r : Polynomial A) (u : ℤ → A) (t : ℤ) :
    r.sum (fun k b => b * (z * u (t + (k : ℤ)))) =
      z * r.sum (fun k b => b * u (t + (k : ℤ))) := by
  rw [Polynomial.sum_over_range'
      (f := fun k b => b * (z * u (t + (k : ℤ)))) _
      (fun k => by simp) _ (Nat.lt_succ_self _),
    Polynomial.sum_over_range' (f := fun k b => b * u (t + (k : ℤ))) _
      (fun k => by simp) _ (Nat.lt_succ_self _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  show r.coeff k * (z * u (t + (k : ℤ))) =
    z * (r.coeff k * u (t + (k : ℤ)))
  rw [← mul_assoc, ← hz, mul_assoc]

/-- Composing with `X - z` for central `z` preserves products. -/
theorem comp_mul_X_sub_C {A : Type*} [Ring A] {z : A} (hz : ∀ a : A, z * a = a * z)
    (p q : Polynomial A) :
    (p * q).comp (Polynomial.X - Polynomial.C z) =
      (p.comp (Polynomial.X - Polynomial.C z)) * (q.comp (Polynomial.X - Polynomial.C z)) := by
  have hcompX : ∀ a : A,
      Commute (Polynomial.C a) (Polynomial.X - Polynomial.C (z)) := by
    intro a
    show Polynomial.C a * (Polynomial.X - Polynomial.C (z)) =
      (Polynomial.X - Polynomial.C (z)) * Polynomial.C a
    apply Polynomial.ext
    intro k
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs with h1 h2
    · omega
    · simp
    · simp only [zero_sub]
      exact (mul_neg _ _).trans ((congrArg Neg.neg (hz a).symm).trans (neg_mul _ _).symm)
    · simp
  show (p * q).eval₂ Polynomial.C _ = (p.eval₂ Polynomial.C _) * (q.eval₂ Polynomial.C _)
  rw [← Polynomial.eval₂RingHom'_apply _ _ hcompX (p * q),
    ← Polynomial.eval₂RingHom'_apply _ _ hcompX p,
    ← Polynomial.eval₂RingHom'_apply _ _ hcompX q, map_mul]

/-- Composing a polynomial denominator with `X - z` and pairing with the
translated series gives the translate of the original pairing. -/
theorem sum_comp_X_sub_C_translate {A : Type*} [Ring A] (z : A)
    (hz : ∀ a : A, z * a = a * z) (e e' : LaurentSeries A)
    (he' : ∀ m : ℤ, e'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ))))
    (q : Polynomial A) : ∀ n : ℤ,
    (q.comp (Polynomial.X - Polynomial.C z)).sum (fun k b => b * e'.coeff (n + (k : ℤ))) =
      ∑ᶠ i : ℕ, (Ring.choose (n - 1) i) • (z ^ i *
        (q.sum (fun k b => b * e.coeff (n - (i : ℤ) + (k : ℤ))))) := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt e
  have hboundE : ∀ (r : Polynomial (A)) (t : ℤ),
      t < N - (r.natDegree : ℤ) →
        r.sum (fun k b => b * e.coeff (t + (k : ℤ))) = 0 := by
    intro r t ht
    rw [Polynomial.sum_over_range' (f := fun k b => b * e.coeff (t + (k : ℤ))) _
      (fun k => by simp) _ (Nat.lt_succ_self _)]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    show r.coeff k * e.coeff (t + (k : ℤ)) = 0
    have hk0 : e.coeff (t + (k : ℤ)) = 0 := hN _ (by omega)
    rw [hk0, mul_zero]
  have hCsum : ∀ (u : ℤ → A) (t : ℤ)
      (a : A),
      (Polynomial.C a).sum (fun k b => b * u (t + (k : ℤ))) = a * u t := by
    intro u t a
    rw [Polynomial.sum_C_index (show (fun k b => b * u (t + (k : ℤ))) 0 0 = 0 by simp)]
    simp
  have hsumadd : ∀ (p₁ p₂ : Polynomial (A))
      (u : ℤ → A) (t : ℤ),
      (p₁ + p₂).sum (fun k b => b * u (t + (k : ℤ))) =
        p₁.sum (fun k b => b * u (t + (k : ℤ))) + p₂.sum (fun k b => b * u (t + (k : ℤ))) := by
    intro p₁ p₂ u t
    exact Polynomial.sum_add_index p₁ p₂ _ (fun k => by simp)
      (fun k b₁ b₂ => by simp [add_mul])
  have hmulcomp := comp_mul_X_sub_C hz
  induction q using Polynomial.induction_on with
  | C a =>
    intro n
    rw [Polynomial.C_comp, hCsum, he' n]
    have hper : ∀ i : ℕ, (Ring.choose (n - 1) i) • ((z) ^ i *
          ((Polynomial.C a).sum (fun k b => b * e.coeff (n - (i : ℤ) + (k : ℤ))))) =
        (Ring.choose (n - 1) i) • ((z) ^ i *
          (a * e.coeff (n - (i : ℤ)))) := by
      intro i
      rw [hCsum]
    rw [finsum_congr hper]
    exact (finsum_translate_mul hN _ _ (hz _) n).symm
  | add p₁ p₂ hp1 hp2 =>
    intro n
    rw [Polynomial.add_comp, hsumadd, hp1 n, hp2 n]
    have hper : ∀ i : ℕ, (Ring.choose (n - 1) i) • ((z) ^ i *
          ((p₁ + p₂).sum (fun k b => b * e.coeff (n - (i : ℤ) + (k : ℤ))))) =
        (Ring.choose (n - 1) i) • ((z) ^ i *
          ((p₁.sum (fun k b => b * e.coeff (n - (i : ℤ) + (k : ℤ)))) +
            (p₂.sum (fun k b => b * e.coeff (n - (i : ℤ) + (k : ℤ)))))) := by
      intro i
      rw [hsumadd]
    rw [finsum_congr hper]
    exact (finsum_translate_add (hboundE p₁) (hboundE p₂) (z) n).symm
  | monomial n a ih =>
    intro m
    have hCX : (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hCX, hmulcomp (Polynomial.C a * Polynomial.X ^ n) Polynomial.X, Polynomial.X_comp,
      sum_mul_X_sub_C_eq z, sum_z_mul_eq hz, ih (m + 1), ih m]
    have hper : ∀ i : ℕ, (Ring.choose (m - 1) i) • ((z) ^ i *
          (((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X).sum
            (fun k b => b * e.coeff (m - (i : ℤ) + (k : ℤ))))) =
        (Ring.choose (m - 1) i) • ((z) ^ i *
          ((Polynomial.C a * Polynomial.X ^ n).sum
            (fun k b => b * e.coeff (m - (i : ℤ) + 1 + (k : ℤ))))) := by
      intro i
      rw [sum_mul_X_eq]
    rw [finsum_congr hper]
    have htr : (∑ᶠ i : ℕ, (Ring.choose (m + 1 - 1) i) • ((z) ^ i *
          ((Polynomial.C a * Polynomial.X ^ n).sum
            (fun k b => b * e.coeff (m + 1 - (i : ℤ) + (k : ℤ)))))) =
        ∑ᶠ i : ℕ, (Ring.choose m i) • ((z) ^ i *
          ((Polynomial.C a * Polynomial.X ^ n).sum
            (fun k b => b * e.coeff (m - (i : ℤ) + 1 + (k : ℤ))))) := by
      apply finsum_congr
      intro i
      rw [show m + 1 - 1 = m by ring, show m + 1 - (i : ℤ) = m - (i : ℤ) + 1 by ring]
    rw [htr]
    exact (finsum_translate_shift (hboundE _) _ _).symm

/-- The translate of the numerator coefficient function of a polynomial is
the coefficient function of its composition with `X - z`. -/
theorem finsum_translate_coeff_comp_X_sub_C {A : Type*} [Ring A] (z : A)
    (hz : ∀ a : A, z * a = a * z) (q : Polynomial A) : ∀ n : ℤ,
    (∑ᶠ i : ℕ, (Ring.choose (n - 1) i) • (z ^ i *
        (if n - (i : ℤ) ≤ 0 then q.coeff (-(n - (i : ℤ))).toNat else 0))) =
      if n ≤ 0 then (q.comp (Polynomial.X - Polynomial.C z)).coeff (-n).toNat else 0 := by
  have hbound2 : ∀ (r : Polynomial (A)) (t : ℤ),
      t < -(r.natDegree : ℤ) →
        (if t ≤ 0 then r.coeff (-t).toNat else 0) = 0 := by
    intro r t ht
    rw [if_pos (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmulcomp := comp_mul_X_sub_C hz
  induction q using Polynomial.induction_on with
  | C a =>
    intro n
    by_cases hn0 : n ≤ 0
    · rw [if_pos hn0]
      by_cases hn : n = 0
      · subst hn
        rw [finsum_eq_single _ 0 (fun i hi => by simp [Polynomial.coeff_C, hi])]
        simp [Polynomial.coeff_C]
      · have h1 : ∀ i : ℕ, (Ring.choose (n - 1) i) • ((z) ^ i *
              (if n - (i : ℤ) ≤ 0 then (Polynomial.C a).coeff (-(n - (i : ℤ))).toNat
                else 0)) = 0 := by
          intro i
          rw [if_pos (by omega : n - (i : ℤ) ≤ 0), Polynomial.coeff_C,
            if_neg (show (-(n - (i : ℤ))).toNat ≠ 0 by omega)]
          simp
        rw [finsum_eq_zero_of_forall_eq_zero h1, Polynomial.C_comp]
        have hne2 : (-n).toNat ≠ 0 := by omega
        simp [Polynomial.coeff_C, hne2]
    · rw [if_neg hn0]
      apply finsum_eq_zero_of_forall_eq_zero
      intro i
      by_cases hi : n - (i : ℤ) ≤ 0
      · rw [if_pos hi]
        have hch : Ring.choose (n - 1) i = 0 := by
          have hcast : ((n - 1).toNat : ℤ) = n - 1 := by omega
          rw [← hcast, Ring.choose_natCast,
            Nat.choose_eq_zero_of_lt (show (n - 1).toNat < i by omega)]
          exact Nat.cast_zero
        simp [hch]
      · rw [if_neg hi]
        simp
  | add p₁ p₂ hp1 hp2 =>
    intro n
    have hterm : ∀ i : ℕ, (Ring.choose (n - 1) i) • ((z) ^ i *
          (if n - (i : ℤ) ≤ 0 then (p₁ + p₂).coeff (-(n - (i : ℤ))).toNat else 0)) =
        (Ring.choose (n - 1) i) • ((z) ^ i *
            (if n - (i : ℤ) ≤ 0 then p₁.coeff (-(n - (i : ℤ))).toNat else 0)) +
          (Ring.choose (n - 1) i) • ((z) ^ i *
            (if n - (i : ℤ) ≤ 0 then p₂.coeff (-(n - (i : ℤ))).toNat else 0)) := by
      intro i
      by_cases hle : n - (i : ℤ) ≤ 0
      · rw [if_pos hle, if_pos hle, if_pos hle, Polynomial.coeff_add, mul_add, smul_add]
      · rw [if_neg hle, if_neg hle, if_neg hle]
        simp
    have h1 : Function.HasFiniteSupport
        (fun i : ℕ => (Ring.choose (n - 1) i) • ((z) ^ i *
          (if n - (i : ℤ) ≤ 0 then p₁.coeff (-(n - (i : ℤ))).toNat else 0))) :=
      finsum_translate_hasFiniteSupport (hbound2 p₁) _ _
    have h2 : Function.HasFiniteSupport
        (fun i : ℕ => (Ring.choose (n - 1) i) • ((z) ^ i *
          (if n - (i : ℤ) ≤ 0 then p₂.coeff (-(n - (i : ℤ))).toNat else 0))) :=
      finsum_translate_hasFiniteSupport (hbound2 p₂) _ _
    rw [finsum_congr hterm, finsum_add_distrib h1 h2, hp1 n, hp2 n]
    by_cases hn0 : n ≤ 0
    · rw [if_pos hn0, if_pos hn0, if_pos hn0, Polynomial.add_comp, Polynomial.coeff_add]
    · rw [if_neg hn0, if_neg hn0, if_neg hn0, add_zero]
  | monomial n a ih =>
    intro m
    have hCX : (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    have hcX : ∀ t : ℤ, (if t ≤ 0 then
          (Polynomial.C a * Polynomial.X ^ (n + 1)).coeff (-t).toNat else 0) =
        (if t + 1 ≤ 0 then (Polynomial.C a * Polynomial.X ^ n).coeff (-(t + 1)).toNat
          else 0) := by
      intro t
      by_cases ht : t + 1 ≤ 0
      · have ht0 : t ≤ 0 := by omega
        rw [if_pos ht0, if_pos ht, hCX,
          show (-t).toNat = (-(t + 1)).toNat + 1 by omega, Polynomial.coeff_mul_X]
      · by_cases ht0 : t ≤ 0
        · have ht_eq : t = 0 := by omega
          subst ht_eq
          rw [if_pos le_rfl, if_neg (by omega : ¬ ((0 : ℤ) + 1 ≤ 0))]
          simp [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
        · rw [if_neg ht0, if_neg ht]
    have hper : ∀ i : ℕ, (Ring.choose (m - 1) i) • ((z) ^ i *
          (if m - (i : ℤ) ≤ 0 then
            (Polynomial.C a * Polynomial.X ^ (n + 1)).coeff (-(m - (i : ℤ))).toNat else 0)) =
        (Ring.choose (m - 1) i) • ((z) ^ i *
          (if m - (i : ℤ) + 1 ≤ 0 then
            (Polynomial.C a * Polynomial.X ^ n).coeff (-(m - (i : ℤ) + 1)).toNat else 0)) := by
      intro i
      rw [hcX (m - (i : ℤ))]
    rw [finsum_congr hper,
      finsum_translate_shift (hbound2 (Polynomial.C a * Polynomial.X ^ n))
        (z) m]
    have htr : (∑ᶠ i : ℕ, (Ring.choose m i) • ((z) ^ i *
          (if m - (i : ℤ) + 1 ≤ 0 then
            (Polynomial.C a * Polynomial.X ^ n).coeff (-(m - (i : ℤ) + 1)).toNat else 0))) =
        ∑ᶠ i : ℕ, (Ring.choose (m + 1 - 1) i) • ((z) ^ i *
          (if m + 1 - (i : ℤ) ≤ 0 then
            (Polynomial.C a * Polynomial.X ^ n).coeff (-(m + 1 - (i : ℤ))).toNat else 0)) := by
      apply finsum_congr
      intro i
      rw [show m - (i : ℤ) + 1 = m + 1 - (i : ℤ) by ring, show m + 1 - 1 = m by ring]
    rw [htr, ih (m + 1), ih m, hCX,
      hmulcomp (Polynomial.C a * Polynomial.X ^ n) Polynomial.X, Polynomial.X_comp]
    by_cases hm : m ≤ 0
    · rw [if_pos hm, if_pos hm]
      by_cases hm1 : m + 1 ≤ 0
      · rw [if_pos hm1, show (-m).toNat = (-(m + 1)).toNat + 1 by omega,
          Polynomial.coeff_mul_X_sub_C, hz]
      · have hm_eq : m = 0 := by omega
        subst hm_eq
        rw [if_neg (by omega : ¬ ((0 : ℤ) + 1 ≤ 0))]
        simp only [neg_zero, Int.toNat_zero]
        rw [coeff_zero_mul_X_sub_C, hz, zero_sub]
    · rw [if_neg hm, if_neg hm, if_neg (show ¬ m + 1 ≤ 0 by omega)]
      simp

/-- The coefficient sum of a product of polynomials is the iterated
coefficient sum. -/
theorem sum_mul_assoc_coeff {A : Type*} [Ring A] (p q : Polynomial A) (c : ℤ → A) (n : ℤ) :
    (p * q).sum (fun k a => a * c (n + (k : ℤ))) =
      p.sum (fun j a => a * (q.sum (fun k b => b * c (n + (j : ℤ) + (k : ℤ))))) := by
  set B := p.natDegree + q.natDegree + 1 with hB
  have hltpq : (p * q).natDegree < B :=
    lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
  have hltp : p.natDegree < B := by omega
  have hltq : q.natDegree < B := by omega
  have hinner : ∀ j : ℤ, q.sum (fun k b => b * c (j + (k : ℤ))) =
      ∑ l ∈ Finset.range B, q.coeff l * c (j + (l : ℤ)) := by
    intro j
    rw [Polynomial.sum_over_range' (f := fun k b => b * c (j + (k : ℤ))) _
      (fun k => by simp) _ hltq]
  rw [Polynomial.sum_over_range' (f := fun k a => a * c (n + (k : ℤ))) _
      (fun k => by simp) _ hltpq,
    Polynomial.sum_over_range' (f := fun j a => a * (q.sum (fun k b => b * c (n + (j : ℤ) + (k : ℤ))))) _
      (fun k => by simp) _ hltp]
  have hRHS : (∑ j ∈ Finset.range B, p.coeff j *
        q.sum (fun k b => b * c (n + (j : ℤ) + (k : ℤ)))) =
      ∑ j ∈ Finset.range B, ∑ l ∈ Finset.range B,
        (p.coeff j * q.coeff l) * c (n + (j : ℤ) + (l : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hinner (n + (j : ℤ)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_assoc]
  rw [hRHS]
  have hLHS : (∑ k ∈ Finset.range B, (p * q).coeff k * c (n + (k : ℤ))) =
      ∑ k ∈ Finset.range B, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (p.coeff ij.1 * q.coeff ij.2) * c (n + (k : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_mul, Finset.sum_mul]
  rw [hLHS, Finset.sum_sigma']
  rw [← Finset.sum_product']
  have hfilter : (∑ x ∈ (Finset.range B).sigma (fun k => Finset.HasAntidiagonal.antidiagonal k),
        (p.coeff x.2.1 * q.coeff x.2.2) * c (n + (x.1 : ℤ))) =
      ∑ ij ∈ (Finset.range B ×ˢ Finset.range B).filter
          (fun ij => ij.1 + ij.2 < B),
        (p.coeff ij.1 * q.coeff ij.2) * c (n + (ij.1 : ℤ) + (ij.2 : ℤ)) := by
    apply Finset.sum_bij (fun x _ => x.2)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      have hx1' : x.1 < B := Finset.mem_range.mp hx1
      have hx2' : x.2.1 + x.2.2 = x.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      have h1 : x.2.1 = y.2.1 := congrArg Prod.fst hxy
      have h2 : x.2.2 = y.2.2 := congrArg Prod.snd hxy
      exact Sigma.ext (by omega) (heq_of_eq hxy)
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      refine ⟨⟨ij.1 + ij.2, ij⟩, ?_, rfl⟩
      simp [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, hij.2]
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      have hx2' : x.2.1 + x.2.2 = x.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx2
      have hcast : (x.1 : ℤ) = (x.2.1 : ℤ) + (x.2.2 : ℤ) := by
        rw [← hx2']
        exact Nat.cast_add _ _
      rw [hcast, mul_assoc, add_assoc, ← mul_assoc]
  rw [hfilter]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ij hij hijnot
  simp only [Finset.mem_filter, not_and] at hijnot
  have hsum : B ≤ ij.1 + ij.2 := by
    have hmem : ij.1 + ij.2 < B ∨ B ≤ ij.1 + ij.2 := lt_or_ge _ _
    rcases hmem with hlt | hge
    · exact absurd hlt (hijnot hij)
    · exact hge
  by_cases hp0 : p.coeff ij.1 = 0
  · simp [hp0]
  · by_cases hq0 : q.coeff ij.2 = 0
    · simp [hq0]
    · exfalso
      have h1 := Polynomial.le_natDegree_of_ne_zero hp0
      have h2 := Polynomial.le_natDegree_of_ne_zero hq0
      omega

end HodgeAtoms
