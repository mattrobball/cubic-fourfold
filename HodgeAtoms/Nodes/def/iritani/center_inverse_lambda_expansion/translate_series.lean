module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Finprod

public section

namespace HodgeAtoms

/-- The coefficients of a Laurent series vanish below some integer. -/
theorem exists_coeff_eq_zero_of_lt {A : Type*} [Zero A] (e : LaurentSeries A) :
    ∃ N : ℤ, ∀ n : ℤ, n < N → e.coeff n = 0 :=
  ⟨e.order, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

/-- Only finitely many terms of the translated coefficient sum are nonzero:
the series coefficients vanish below a fixed integer. -/
theorem finsum_translate_hasFiniteSupport {A : Type*} [Ring A] {c : ℤ → A} {N : ℤ}
    (hc : ∀ n : ℤ, n < N → c n = 0) (z : A) (m : ℤ) :
    Function.HasFiniteSupport
      (fun i : ℕ => (Ring.choose (m - 1) i) • (z ^ i * c (m - i))) := by
  show (Function.support _).Finite
  refine Set.Finite.subset (Finset.finite_toSet (Finset.range ((m - N).toNat + 1))) ?_
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  replace hlt : (m - N).toNat + 1 ≤ i := Nat.le_of_not_lt hlt
  have hci : c (m - i) = 0 := hc (m - i) (by omega)
  simp [hci] at hi

/-- Pascal's rule for the translated coefficient sum: shifting the series by
one index corresponds to `e'_{m+1} - z e'_m`. -/
theorem finsum_translate_shift {A : Type*} [Ring A] {c : ℤ → A} {N : ℤ}
    (hc : ∀ n : ℤ, n < N → c n = 0) (z : A) (m : ℤ) :
    (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ) + 1))) =
      (∑ᶠ i : ℕ, (Ring.choose m i) • (z ^ i * c (m - (i : ℤ) + 1))) -
        z * (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ)))) := by
  set B := (m + 1 - N).toNat with hB
  have hBge : m + 1 - N ≤ (B : ℤ) := by omega
  have hlt : ∀ i : ℕ, B < i → m - (i : ℤ) + 1 < N ∧ m - (i : ℤ) < N := by
    intro i hi
    have hi' : (B : ℤ) < (i : ℤ) := by exact_mod_cast hi
    constructor <;> omega
  have hs1 : Function.support
      (fun i : ℕ => (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ) + 1))) ⊆
      ↑(Finset.range (B + 1)) := by
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    have hiB : B < i := by omega
    simp [hc _ (hlt i hiB).1] at hi
  have hs2 : Function.support
      (fun i : ℕ => (Ring.choose m i) • (z ^ i * c (m - (i : ℤ) + 1))) ⊆
      ↑(Finset.range (B + 1)) := by
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    have hiB : B < i := by omega
    simp [hc _ (hlt i hiB).1] at hi
  have hs3 : Function.support
      (fun i : ℕ => (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ)))) ⊆
      ↑(Finset.range (B + 1)) := by
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    have hiB : B < i := by omega
    simp [hc _ (hlt i hiB).2] at hi
  rw [finsum_eq_sum_of_support_subset _ hs1, finsum_eq_sum_of_support_subset _ hs2,
    finsum_eq_sum_of_support_subset _ hs3, Finset.mul_sum]
  have hsmul : ∀ (k : ℤ) (x y : A), y * (k • x) = k • (y * x) := by
    intro k x y
    simp only [zsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, (Int.cast_commute k y).eq]
  have hz3 : ∀ i : ℕ, z * ((Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ)))) =
      (Ring.choose (m - 1) i) • (z ^ (i + 1) * c (m - (i : ℤ))) := by
    intro i
    rw [hsmul, ← mul_assoc, ← pow_succ']
  rw [Finset.sum_congr rfl (fun i _ => hz3 i)]
  have hb3 : (Ring.choose (m - 1) B) • (z ^ (B + 1) * c (m - (B : ℤ))) = 0 := by
    have hltB : m - (B : ℤ) < N := by omega
    simp [hc _ hltB]
  have hterm : ∀ i : ℕ, (Ring.choose m (i + 1)) • (z ^ (i + 1) * c (m - ((i + 1 : ℕ) : ℤ) + 1)) =
      (Ring.choose (m - 1) i) • (z ^ (i + 1) * c (m - (i : ℤ))) +
        (Ring.choose (m - 1) (i + 1)) • (z ^ (i + 1) * c (m - ((i + 1 : ℕ) : ℤ) + 1)) := by
    intro i
    have hch : Ring.choose m (i + 1) = Ring.choose (m - 1) i + Ring.choose (m - 1) (i + 1) := by
      have h := Ring.choose_succ_succ (m - 1) i
      rwa [show (m - 1) + 1 = m by ring] at h
    have hidx : m - ((i + 1 : ℕ) : ℤ) + 1 = m - (i : ℤ) := by
      push_cast
      ring
    rw [hidx, hch, add_zsmul]
  have hS1 : (∑ i ∈ Finset.range (B + 1),
        (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ) + 1))) =
      (∑ i ∈ Finset.range B,
        (Ring.choose (m - 1) (i + 1)) • (z ^ (i + 1) * c (m - ((i + 1 : ℕ) : ℤ) + 1))) +
        c (m + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hS2 : (∑ i ∈ Finset.range (B + 1),
        (Ring.choose m i) • (z ^ i * c (m - (i : ℤ) + 1))) =
      (∑ i ∈ Finset.range B,
        (Ring.choose m (i + 1)) • (z ^ (i + 1) * c (m - ((i + 1 : ℕ) : ℤ) + 1))) +
        c (m + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hS3 : (∑ i ∈ Finset.range (B + 1),
        (Ring.choose (m - 1) i) • (z ^ (i + 1) * c (m - (i : ℤ)))) =
      ∑ i ∈ Finset.range B, (Ring.choose (m - 1) i) • (z ^ (i + 1) * c (m - (i : ℤ))) := by
    rw [Finset.sum_range_succ, hb3, add_zero]
  rw [hS1, hS2, hS3]
  have hsum : (∑ i ∈ Finset.range B,
        (Ring.choose m (i + 1)) • (z ^ (i + 1) * c (m - ((i + 1 : ℕ) : ℤ) + 1))) =
      (∑ i ∈ Finset.range B, (Ring.choose (m - 1) i) • (z ^ (i + 1) * c (m - (i : ℤ)))) +
        (∑ i ∈ Finset.range B,
          (Ring.choose (m - 1) (i + 1)) • (z ^ (i + 1) * c (m - ((i + 1 : ℕ) : ℤ) + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum]
  abel

/-- The translated coefficient sum commutes with multiplication by a constant
when the translation element is central against it. -/
theorem finsum_translate_mul {A : Type*} [Ring A] {c : ℤ → A} {N : ℤ}
    (hc : ∀ n : ℤ, n < N → c n = 0) (z b : A) (hz : Commute z b) (m : ℤ) :
    (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * (b * c (m - (i : ℤ))))) =
      b * (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ)))) := by
  have hsmul : ∀ (k : ℤ) (x y : A), y * (k • x) = k • (y * x) := by
    intro k x y
    simp only [zsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, (Int.cast_commute k y).eq]
  rw [mul_finsum' _ _ (finsum_translate_hasFiniteSupport hc z m)]
  apply finsum_congr
  intro i
  rw [hsmul, ← mul_assoc (z ^ i) b, ← mul_assoc b (z ^ i), ← (hz.pow_left i).eq]

/-- The translated coefficient sum is additive in the coefficient function. -/
theorem finsum_translate_add {A : Type*} [Ring A] {c d : ℤ → A} {N₁ N₂ : ℤ}
    (hc : ∀ n : ℤ, n < N₁ → c n = 0) (hd : ∀ n : ℤ, n < N₂ → d n = 0) (z : A) (m : ℤ) :
    (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * (c (m - (i : ℤ)) + d (m - (i : ℤ))))) =
      (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ)))) +
        (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * d (m - (i : ℤ)))) := by
  have hterm : ∀ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * (c (m - (i : ℤ)) + d (m - (i : ℤ)))) =
      (Ring.choose (m - 1) i) • (z ^ i * c (m - (i : ℤ))) +
        (Ring.choose (m - 1) i) • (z ^ i * d (m - (i : ℤ))) := by
    intro i
    rw [mul_add, smul_add]
  rw [finsum_congr hterm]
  exact finsum_add_distrib (finsum_translate_hasFiniteSupport hc z m)
    (finsum_translate_hasFiniteSupport hd z m)

/-- Substituting `λ - z` for `λ` in a Laurent series in `1 / λ` gives a Laurent
series: its coefficient at `m` is the finite sum over `i` of
`Ring.choose (m - 1) i • (z ^ i * e_{m-i})`. -/
@[blueprint "laurent_inverse_translate_exists"]
theorem laurent_inverse_translate_exists {A : Type*} [Ring A] (z : A) (e : LaurentSeries A) :
    ∃ e' : LaurentSeries A, ∀ m : ℤ,
      e'.coeff m = ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ))) := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt e
  have hsupp : Function.support
      (fun m : ℤ => ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ)))) ⊆
      Set.Ici N := by
    intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    simp only [Set.mem_Ici]
    by_contra hlt
    replace hlt : m < N := not_le.mp hlt
    apply hm
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    have hi0 : e.coeff (m - (i : ℤ)) = 0 := hN _ (by omega)
    simp [hi0]
  have hIci : (Set.Ici N).IsPWO := by
    intro f
    by_contra hcon
    have hf0 : N ≤ (f 0).1 := (f 0).2
    have hdec : ∀ n : ℕ, (f n).1 + (n : ℤ) ≤ (f 0).1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have h1 : ¬ (f k).1 ≤ (f (k + 1)).1 := by
          intro hle
          exact hcon ⟨k, k + 1, Nat.lt_succ_self k, hle⟩
        have h2 : (f (k + 1)).1 < (f k).1 := not_le.mp h1
        have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        omega
    have hn := hdec ((f 0).1 - N + 1).toNat
    have hfmem : N ≤ (f ((f 0).1 - N + 1).toNat).1 := (f _).2
    have hcast2 : ((((f 0).1 - N + 1).toNat : ℕ) : ℤ) = (f 0).1 - N + 1 := by omega
    omega
  exact ⟨HahnSeries.mk _ (hIci.mono hsupp), fun m => rfl⟩

/-- The translated series of the shifted series `λ e` is `(λ - z)` times the
translated series of `e`, coefficient by coefficient. -/
@[blueprint "laurent_inverse_translate_shift"]
theorem laurent_inverse_translate_shift {A : Type*} [Ring A] (z : A)
    (e e₁ e' e₁' : LaurentSeries A)
    (he' : ∀ m : ℤ, e'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ))))
    (he₁' : ∀ m : ℤ, e₁'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e₁.coeff (m - (i : ℤ))))
    (hshift : ∀ n : ℤ, e₁.coeff n = e.coeff (n + 1)) (m : ℤ) :
    e₁'.coeff m = e'.coeff (m + 1) - z * e'.coeff m := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt e
  rw [he₁' m, he' (m + 1), he' m]
  have h1 : (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e₁.coeff (m - (i : ℤ)))) =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ) + 1)) := by
    apply finsum_congr
    intro i
    rw [hshift]
  have h2 : (∑ᶠ i : ℕ, (Ring.choose (m + 1 - 1) i) • (z ^ i * e.coeff (m + 1 - (i : ℤ)))) =
      ∑ᶠ i : ℕ, (Ring.choose m i) • (z ^ i * e.coeff (m - (i : ℤ) + 1)) := by
    apply finsum_congr
    intro i
    rw [show m + 1 - 1 = m by ring, show m + 1 - (i : ℤ) = m - (i : ℤ) + 1 by ring]
  rw [h1, h2]
  exact finsum_translate_shift hN z m

/-- The translated series of `b e`, with `z` central, is `b` times the
translated series of `e`. -/
@[blueprint "laurent_inverse_translate_mul"]
theorem laurent_inverse_translate_mul {A : Type*} [Ring A] (z b : A)
    (hz : ∀ a : A, z * a = a * z)
    (e e₁ e' e₁' : LaurentSeries A)
    (he' : ∀ m : ℤ, e'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ))))
    (he₁' : ∀ m : ℤ, e₁'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e₁.coeff (m - (i : ℤ))))
    (hmul : ∀ n : ℤ, e₁.coeff n = b * e.coeff n) (m : ℤ) :
    e₁'.coeff m = b * e'.coeff m := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt e
  rw [he₁' m, he' m]
  have h1 : (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e₁.coeff (m - (i : ℤ)))) =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * (b * e.coeff (m - (i : ℤ)))) := by
    apply finsum_congr
    intro i
    rw [hmul]
  rw [h1]
  exact finsum_translate_mul hN z b (hz b) m

/-- Translation of Laurent series is additive in the series. -/
@[blueprint "laurent_inverse_translate_add"]
theorem laurent_inverse_translate_add {A : Type*} [Ring A] (z : A)
    (e f e' f' g' : LaurentSeries A)
    (he' : ∀ m : ℤ, e'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * e.coeff (m - (i : ℤ))))
    (hf' : ∀ m : ℤ, f'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * f.coeff (m - (i : ℤ))))
    (hg' : ∀ m : ℤ, g'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * (e + f).coeff (m - (i : ℤ)))) (m : ℤ) :
    g'.coeff m = e'.coeff m + f'.coeff m := by
  obtain ⟨N₁, hN₁⟩ := exists_coeff_eq_zero_of_lt e
  obtain ⟨N₂, hN₂⟩ := exists_coeff_eq_zero_of_lt f
  rw [hg' m, he' m, hf' m]
  have h1 : (∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * (e + f).coeff (m - (i : ℤ)))) =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) •
        (z ^ i * (e.coeff (m - (i : ℤ)) + f.coeff (m - (i : ℤ)))) := by
    apply finsum_congr
    intro i
    rw [HahnSeries.coeff_add]
  rw [h1]
  exact finsum_translate_add hN₁ hN₂ z m

end HodgeAtoms
