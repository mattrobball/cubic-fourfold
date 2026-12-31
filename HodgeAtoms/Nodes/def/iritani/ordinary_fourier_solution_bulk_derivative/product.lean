module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.LinearCombination

public section

open scoped Classical

namespace HodgeAtoms

/-- Koszul sign between two index blocks `(l, m)` and `(l', m')` for the signed
convolution of bulk families: the Koszul sign of the concatenation of the sorted
words of the two monomials. -/
noncomputable def bulkProdSign {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (x y : L × (J →₀ ℕ)) : ℤ :=
  bulkKoszulSign theta ((x.2.toMultiset.sort (· ≤ ·) ++ y.2.toMultiset.sort (· ≤ ·)).get)

/-- The pair sign is `(-1)` to the cross exponent of the two monomials. -/
theorem bulkProdSign_eq {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (x y : L × (J →₀ ℕ)) :
    bulkProdSign theta x y = (-1) ^ bulkCrossExp theta x.2 y.2 :=
  bulkKoszulSign_sort_append theta x.2 y.2

/-- Sign picked up by the left derivative at `a` when it moves past a block with
monomial `m`: `-1` exactly when `theta a` is odd and the parity of `m` is odd. -/
noncomputable def bulkDerivSign {J : Type*} (theta : J → ℤ) (a : J) (m : J →₀ ℕ) : ℤ :=
  if Odd (theta a) ∧ Odd (m.sum fun j n => (n : ℤ) * theta j) then -1 else 1

/-- Signed convolution product of two `ℂ`-valued families on `L × (J →₀ ℕ)`: the sum
over pairs summing to the target index, with the Koszul pair sign. -/
noncomputable def bulkFamilyProd {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (F G : (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) : ℂ :=
  ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
    if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2 else 0

/-- Twisted signed convolution product, with the extra derivative sign of the first
block. -/
noncomputable def bulkFamilyProdTw {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (F G : (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) : ℂ :=
  ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
    if p.1 + p.2 = s then
      (bulkDerivSign theta a p.1.2 : ℂ) * (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2
    else 0

/-- Left derivative at `a` of a family: `(DF) s = C(a, s.2) • F (s + e_a)` where `C` is
`fourierLeftBulkCoefficient`. -/
noncomputable def bulkFamilyDeriv {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (F : (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) : ℂ :=
  (fourierLeftBulkCoefficient theta a s.2 : ℂ) * F (s.1, s.2 + Finsupp.single a 1)

/-- The cross exponent is additive in the first monomial. -/
theorem bulkCrossExp_add_left {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₁' m₂ : J →₀ ℕ) :
    bulkCrossExp theta (m₁ + m₁') m₂ =
      bulkCrossExp theta m₁ m₂ + bulkCrossExp theta m₁' m₂ := by
  rw [bulkCrossExp_def, bulkCrossExp_def, bulkCrossExp_def,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

/-- The cross exponent is additive in the second monomial. -/
theorem bulkCrossExp_add_right {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₂ m₂' : J →₀ ℕ) :
    bulkCrossExp theta m₁ (m₂ + m₂') =
      bulkCrossExp theta m₁ m₂ + bulkCrossExp theta m₁ m₂' := by
  have hinner : ∀ j : J, (m₂ + m₂').sum (fun k nk =>
        if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) =
      (m₂.sum fun k nk => if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) +
        (m₂'.sum fun k nk => if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) := by
    intro j
    rw [Finsupp.sum_add_index']
    · intro k
      by_cases hc : Odd (theta j) ∧ Odd (theta k) ∧ k < j <;> simp [hc]
    · intro k n₁ n₂
      by_cases hc : Odd (theta j) ∧ Odd (theta k) ∧ k < j <;> simp [hc]
  rw [bulkCrossExp_def, bulkCrossExp_def, bulkCrossExp_def]
  simp only [hinner, mul_add]
  simp only [Finsupp.sum, Finset.sum_add_distrib]

/-- Per-pair derivative identity (in `ℤ`): for `m₁ + m₂ = m + e_a` with `m`
odd-squarefree, the total left coefficient times the pair sign splits into the term
hitting the first block plus the signed term hitting the second block. -/
theorem bulkDeriv_pair {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J)
    (m m₁ m₂ : J →₀ ℕ) (hm : m₁ + m₂ = m + Finsupp.single a 1)
    (hsq : ∀ j, Odd (theta j) → m j ≤ 1) :
    fourierLeftBulkCoefficient theta a m * (-1) ^ bulkCrossExp theta m₁ m₂ =
      (if Finsupp.single a 1 ≤ m₁ then
        (-1) ^ bulkCrossExp theta (m₁ - Finsupp.single a 1) m₂ *
          fourierLeftBulkCoefficient theta a (m₁ - Finsupp.single a 1) else 0) +
      bulkDerivSign theta a m₁ *
        (if Finsupp.single a 1 ≤ m₂ then
          (-1) ^ bulkCrossExp theta m₁ (m₂ - Finsupp.single a 1) *
            fourierLeftBulkCoefficient theta a (m₂ - Finsupp.single a 1) else 0) := by
  have hm_i : ∀ j, m₁ j + m₂ j = m j + (Finsupp.single a 1) j := fun j => by
    have h := DFunLike.congr_fun hm j
    simp only [Finsupp.add_apply] at h
    exact h
  have hm_ne : ∀ j, j ≠ a → m₁ j + m₂ j = m j := fun j hj => by
    have h := hm_i j
    rw [Finsupp.single_eq_of_ne hj] at h
    simpa using h
  have hsq1 : ∀ j, Odd (theta j) → j ≠ a → m₁ j ≤ 1 := fun j hj hja => by
    have h1 := hsq j hj
    have h2 := hm_ne j hja
    omega
  have hsq2 : ∀ j, Odd (theta j) → j ≠ a → m₂ j ≤ 1 := fun j hj hja => by
    have h1 := hsq j hj
    have h2 := hm_ne j hja
    omega
  have hma : m₁ a + m₂ a = m a + 1 := by
    have h := hm_i a
    simp only [Finsupp.single_eq_same] at h
    omega
  have hsingle_le : ∀ r : J →₀ ℕ, Finsupp.single a 1 ≤ r ↔ 1 ≤ r a := by
    intro r
    constructor
    · intro h
      have h2 := h a
      simpa [Finsupp.single_eq_same] using h2
    · intro h
      intro j
      by_cases hj : j = a
      · subst hj
        simpa [Finsupp.single_eq_same] using h
      · simp [Finsupp.single_eq_of_ne hj]
  have hsubadd : ∀ r : J →₀ ℕ, Finsupp.single a 1 ≤ r →
      (r - Finsupp.single a 1) + Finsupp.single a 1 = r := by
    intro r hr
    ext j
    show r j - (Finsupp.single a 1) j + (Finsupp.single a 1) j = r j
    have hj1 : (Finsupp.single a 1) j ≤ r j := hr j
    omega
  have hcross1 : ∀ r₁ r₂ : J →₀ ℕ, Finsupp.single a 1 ≤ r₁ → bulkCrossExp theta r₁ r₂ =
      bulkCrossExp theta (r₁ - Finsupp.single a 1) r₂ + bulkCrossExp theta (Finsupp.single a 1) r₂ := by
    intro r₁ r₂ hle
    conv_lhs => rw [← hsubadd r₁ hle]
    exact bulkCrossExp_add_left theta _ _ _
  have hcross2 : ∀ r₁ r₂ : J →₀ ℕ, Finsupp.single a 1 ≤ r₂ → bulkCrossExp theta r₁ r₂ =
      bulkCrossExp theta r₁ (r₂ - Finsupp.single a 1) + bulkCrossExp theta r₁ (Finsupp.single a 1) := by
    intro r₁ r₂ hle
    calc bulkCrossExp theta r₁ r₂ = bulkCrossExp theta r₁ ((r₂ - Finsupp.single a 1) + Finsupp.single a 1) := by
          rw [hsubadd r₂ hle]
      _ = bulkCrossExp theta r₁ (r₂ - Finsupp.single a 1) + bulkCrossExp theta r₁ (Finsupp.single a 1) :=
          bulkCrossExp_add_right theta _ _ _
  have hpow2 : ∀ n : ℕ, (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
    intro n
    rw [← pow_add]
    exact Even.neg_one_pow ⟨n, rfl⟩
  have hσ1 : ∀ r₁ r₂ : J →₀ ℕ,
      bulkCrossExp theta r₁ r₂ = bulkCrossExp theta (r₁ - Finsupp.single a 1) r₂ +
        bulkCrossExp theta (Finsupp.single a 1) r₂ →
      (-1 : ℤ) ^ bulkCrossExp theta (r₁ - Finsupp.single a 1) r₂ =
        (-1) ^ bulkCrossExp theta r₁ r₂ * (-1) ^ bulkCrossExp theta (Finsupp.single a 1) r₂ := by
    intro r₁ r₂ hdec
    have hσ : (-1 : ℤ) ^ bulkCrossExp theta r₁ r₂ =
        (-1) ^ bulkCrossExp theta (r₁ - Finsupp.single a 1) r₂ *
          (-1) ^ bulkCrossExp theta (Finsupp.single a 1) r₂ := by
      rw [hdec, pow_add]
    rw [hσ, mul_assoc, hpow2, mul_one]
  have hσ2 : ∀ r₁ r₂ : J →₀ ℕ,
      bulkCrossExp theta r₁ r₂ = bulkCrossExp theta r₁ (r₂ - Finsupp.single a 1) +
        bulkCrossExp theta r₁ (Finsupp.single a 1) →
      (-1 : ℤ) ^ bulkCrossExp theta r₁ (r₂ - Finsupp.single a 1) =
        (-1) ^ bulkCrossExp theta r₁ r₂ * (-1) ^ bulkCrossExp theta r₁ (Finsupp.single a 1) := by
    intro r₁ r₂ hdec
    have hσ : (-1 : ℤ) ^ bulkCrossExp theta r₁ r₂ =
        (-1) ^ bulkCrossExp theta r₁ (r₂ - Finsupp.single a 1) *
          (-1) ^ bulkCrossExp theta r₁ (Finsupp.single a 1) := by
      rw [hdec, pow_add]
    rw [hσ, mul_assoc, hpow2, mul_one]
  have hC : ∀ r : J →₀ ℕ, fourierLeftBulkCoefficient theta a r =
      if ∃ i, Odd (theta i) ∧ 1 < r i + (Finsupp.single a 1) i then 0
      else (-1) ^ (if Odd (theta a) then bulkBeforeExp theta a r else 0) * ((r a : ℤ) + 1) := by
    intro r
    rw [fourierLeftBulkCoefficient_def, ← bulkBeforeExp_def]
  have hz_m : (∃ i, Odd (theta i) ∧ 1 < m i + (Finsupp.single a 1) i) ↔
      (Odd (theta a) ∧ m a = 1) := by
    constructor
    · rintro ⟨i, hi, hlt⟩
      by_cases hia : i = a
      · subst hia
        simp only [Finsupp.single_eq_same] at hlt
        have hle := hsq i hi
        exact ⟨hi, by omega⟩
      · have hle := hsq i hi
        rw [Finsupp.single_eq_of_ne hia] at hlt
        simp at hlt
        omega
    · rintro ⟨hoa, hma1⟩
      exact ⟨a, hoa, by simp [Finsupp.single_eq_same, hma1]⟩
  have hz_sub : ∀ r : J →₀ ℕ, Finsupp.single a 1 ≤ r →
      ((∃ i, Odd (theta i) ∧ 1 < ((r - Finsupp.single a 1 : J →₀ ℕ) i) + (Finsupp.single a 1) i) ↔
        (∃ i, Odd (theta i) ∧ 1 < r i)) := by
    intro r hr
    have hpt : ∀ i, ((r - Finsupp.single a 1 : J →₀ ℕ) i) + (Finsupp.single a 1) i = r i := by
      intro i
      have h := DFunLike.congr_fun (hsubadd r hr) i
      simpa only [Finsupp.add_apply] using h
    constructor
    · rintro ⟨i, hi, hlt⟩
      exact ⟨i, hi, by have hpti := hpt i; omega⟩
    · rintro ⟨i, hi, hlt⟩
      exact ⟨i, hi, by have hpti := hpt i; omega⟩
  have hBexp_m : bulkBeforeExp theta a m =
      bulkBeforeExp theta a m₁ + bulkBeforeExp theta a m₂ := by
    have h1 : bulkBeforeExp theta a (m + Finsupp.single a 1) = bulkBeforeExp theta a m := by
      rw [bulkBeforeExp_add, bulkBeforeExp_single, add_zero]
    rw [← hm, bulkBeforeExp_add] at h1
    exact h1.symm
  have hBexp_sub : ∀ r : J →₀ ℕ, Finsupp.single a 1 ≤ r →
      bulkBeforeExp theta a (r - Finsupp.single a 1) = bulkBeforeExp theta a r := by
    intro r hr
    have h1 : bulkBeforeExp theta a r = bulkBeforeExp theta a (r - Finsupp.single a 1) := by
      conv_lhs => rw [← hsubadd r hr]
      rw [bulkBeforeExp_add, bulkBeforeExp_single, add_zero]
    exact h1.symm
  have hderivSign : Odd (theta a) → bulkDerivSign theta a m₁ =
      (-1 : ℤ) ^ (bulkBeforeExp theta a m₁ + bulkAfterExp theta a m₁ + m₁ a) := by
    intro haodd
    unfold bulkDerivSign
    by_cases hpar : Odd (m₁.sum fun j n => (n : ℤ) * theta j)
    · rw [if_pos ⟨haodd, hpar⟩]
      have hodd1 : Odd (bulkBeforeExp theta a m₁ + bulkAfterExp theta a m₁ + m₁ a) := by
        have h2 : Odd (bulkOddExp theta m₁) := (bulkOddExp_parity theta m₁).mp hpar
        rw [bulkOddExp_eq, if_pos haodd] at h2
        exact h2
      obtain ⟨k, hk⟩ := hodd1
      rw [hk]
      simp [pow_add, pow_mul]
    · rw [if_neg (fun h => hpar h.2)]
      have hneven : ¬ Odd (bulkBeforeExp theta a m₁ + bulkAfterExp theta a m₁ + m₁ a) := by
        intro h2
        apply hpar
        rw [bulkOddExp_parity]
        rw [bulkOddExp_eq, if_pos haodd]
        exact h2
      have heven : Even (bulkBeforeExp theta a m₁ + bulkAfterExp theta a m₁ + m₁ a) :=
        Nat.not_odd_iff_even.mp hneven
      obtain ⟨k, hk⟩ := heven
      rw [hk, pow_add, hpow2]
  by_cases haodd : Odd (theta a)
  · by_cases hma1 : m a = 1
    · have hCm : fourierLeftBulkCoefficient theta a m = 0 := by
        rw [hC m, if_pos (hz_m.mpr ⟨haodd, hma1⟩)]
      have hsum2 : m₁ a + m₂ a = 2 := by omega
      by_cases h1a : m₁ a = 1
      · have h2a : m₂ a = 1 := by omega
        have he1 : Finsupp.single a 1 ≤ m₁ := (hsingle_le m₁).mpr (by omega)
        have he2 : Finsupp.single a 1 ≤ m₂ := (hsingle_le m₂).mpr (by omega)
        have hnr1 : ¬ ∃ i, Odd (theta i) ∧ 1 < m₁ i := by
          rintro ⟨i, hi, hlt⟩
          by_cases hia : i = a
          · subst hia; omega
          · have := hsq1 i hi hia; omega
        have hnr2 : ¬ ∃ i, Odd (theta i) ∧ 1 < m₂ i := by
          rintro ⟨i, hi, hlt⟩
          by_cases hia : i = a
          · subst hia; omega
          · have := hsq2 i hi hia; omega
        have hC1 : fourierLeftBulkCoefficient theta a (m₁ - Finsupp.single a 1) =
            (-1 : ℤ) ^ bulkBeforeExp theta a m₁ := by
          rw [hC, if_neg (fun h => hnr1 ((hz_sub m₁ he1).mp h)), if_pos haodd, hBexp_sub m₁ he1]
          simp [Finsupp.sub_apply, Finsupp.single_eq_same, h1a]
        have hC2 : fourierLeftBulkCoefficient theta a (m₂ - Finsupp.single a 1) =
            (-1 : ℤ) ^ bulkBeforeExp theta a m₂ := by
          rw [hC, if_neg (fun h => hnr2 ((hz_sub m₂ he2).mp h)), if_pos haodd, hBexp_sub m₂ he2]
          simp [Finsupp.sub_apply, Finsupp.single_eq_same, h2a]
        have hσ1' := hσ1 m₁ m₂ (hcross1 _ _ he1)
        have hσ2' := hσ2 m₁ m₂ (hcross2 _ _ he2)
        rw [bulkCrossExp_single_left, if_pos haodd] at hσ1'
        rw [bulkCrossExp_single_right, if_pos haodd] at hσ2'
        rw [hCm, if_pos he1, if_pos he2, hC1, hC2, hσ1', hσ2', hderivSign haodd, h1a,
          pow_add, pow_add]
        simp only [pow_one]
        set s : ℤ := (-1) ^ bulkCrossExp theta m₁ m₂ with hs
        set u : ℤ := (-1) ^ bulkBeforeExp theta a m₁ with hu
        set v : ℤ := (-1) ^ bulkBeforeExp theta a m₂ with hv
        set w : ℤ := (-1) ^ bulkAfterExp theta a m₁ with hw
        have hw2 : w * w = 1 := hpow2 _
        have hfactor : ((u * w) * -1) * ((s * w) * v) = -(s * v * u) * (w * w) := by ring
        rw [hfactor, hw2]
        ring
      · by_cases h1a0 : m₁ a = 0
        · have h2a : m₂ a = 2 := by omega
          have he1 : ¬ Finsupp.single a 1 ≤ m₁ := by
            intro hle
            have := (hsingle_le m₁).mp hle
            omega
          have he2 : Finsupp.single a 1 ≤ m₂ := (hsingle_le m₂).mpr (by omega)
          have hC2 : fourierLeftBulkCoefficient theta a (m₂ - Finsupp.single a 1) = 0 := by
            rw [hC, if_pos ((hz_sub m₂ he2).mpr ⟨a, haodd, by omega⟩)]
          rw [hCm, if_neg he1, if_pos he2, hC2]
          simp
        · have h1a2 : m₁ a = 2 := by omega
          have h2a : m₂ a = 0 := by omega
          have he1 : Finsupp.single a 1 ≤ m₁ := (hsingle_le m₁).mpr (by omega)
          have he2 : ¬ Finsupp.single a 1 ≤ m₂ := by
            intro hle
            have := (hsingle_le m₂).mp hle
            omega
          have hC1 : fourierLeftBulkCoefficient theta a (m₁ - Finsupp.single a 1) = 0 := by
            rw [hC, if_pos ((hz_sub m₁ he1).mpr ⟨a, haodd, by omega⟩)]
          rw [hCm, if_pos he1, if_neg he2, hC1]
          simp
    · have hma0 : m a = 0 := by
        have hle := hsq a haodd
        omega
      have hCm : fourierLeftBulkCoefficient theta a m =
          (-1 : ℤ) ^ bulkBeforeExp theta a m := by
        rw [hC m, if_neg (fun h => by
          have hh := (hz_m.mp h).2
          omega), if_pos haodd]
        simp [hma0]
      by_cases h1a : m₁ a = 1
      · have h2a : m₂ a = 0 := by omega
        have he1 : Finsupp.single a 1 ≤ m₁ := (hsingle_le m₁).mpr (by omega)
        have he2 : ¬ Finsupp.single a 1 ≤ m₂ := by
          intro hle
          have := (hsingle_le m₂).mp hle
          omega
        have hnr1 : ¬ ∃ i, Odd (theta i) ∧ 1 < m₁ i := by
          rintro ⟨i, hi, hlt⟩
          by_cases hia : i = a
          · subst hia; omega
          · have := hsq1 i hi hia; omega
        have hC1 : fourierLeftBulkCoefficient theta a (m₁ - Finsupp.single a 1) =
            (-1 : ℤ) ^ bulkBeforeExp theta a m₁ := by
          rw [hC, if_neg (fun h => hnr1 ((hz_sub m₁ he1).mp h)), if_pos haodd, hBexp_sub m₁ he1]
          simp [Finsupp.sub_apply, Finsupp.single_eq_same, h1a]
        have hσ1' := hσ1 m₁ m₂ (hcross1 _ _ he1)
        rw [bulkCrossExp_single_left, if_pos haodd] at hσ1'
        rw [hCm, if_pos he1, if_neg he2, hC1, hσ1', hBexp_m, pow_add]
        simp only [mul_zero, add_zero]
        ring
      · have h1a0 : m₁ a = 0 := by omega
        have h2a : m₂ a = 1 := by omega
        have he1 : ¬ Finsupp.single a 1 ≤ m₁ := by
          intro hle
          have := (hsingle_le m₁).mp hle
          omega
        have he2 : Finsupp.single a 1 ≤ m₂ := (hsingle_le m₂).mpr (by omega)
        have hnr2 : ¬ ∃ i, Odd (theta i) ∧ 1 < m₂ i := by
          rintro ⟨i, hi, hlt⟩
          by_cases hia : i = a
          · subst hia; omega
          · have := hsq2 i hi hia; omega
        have hC2 : fourierLeftBulkCoefficient theta a (m₂ - Finsupp.single a 1) =
            (-1 : ℤ) ^ bulkBeforeExp theta a m₂ := by
          rw [hC, if_neg (fun h => hnr2 ((hz_sub m₂ he2).mp h)), if_pos haodd, hBexp_sub m₂ he2]
          simp [Finsupp.sub_apply, Finsupp.single_eq_same, h2a]
        have hσ2' := hσ2 m₁ m₂ (hcross2 _ _ he2)
        rw [bulkCrossExp_single_right, if_pos haodd] at hσ2'
        have hw : (-1 : ℤ) ^ bulkAfterExp theta a m₁ * (-1) ^ bulkAfterExp theta a m₁ = 1 :=
          hpow2 _
        have hfactor : ((-1 : ℤ) ^ bulkBeforeExp theta a m₁ * (-1) ^ bulkAfterExp theta a m₁) *
            (((-1) ^ bulkCrossExp theta m₁ m₂ * (-1) ^ bulkAfterExp theta a m₁) *
              (-1) ^ bulkBeforeExp theta a m₂) =
            ((-1) ^ bulkBeforeExp theta a m₁ * (-1) ^ bulkBeforeExp theta a m₂ *
              (-1) ^ bulkCrossExp theta m₁ m₂) *
              ((-1) ^ bulkAfterExp theta a m₁ * (-1) ^ bulkAfterExp theta a m₁) := by ring
        rw [hCm, if_neg he1, if_pos he2, hC2, hσ2', hderivSign haodd, h1a0, hBexp_m]
        simp only [add_zero, zero_add, mul_zero, add_zero]
        rw [pow_add, pow_add, hfactor, hw, mul_one]
  · have hCm : fourierLeftBulkCoefficient theta a m = (m a : ℤ) + 1 := by
      rw [hC m, if_neg (fun h => haodd (hz_m.mp h).1), if_neg haodd]
      simp
    have hnr_gen : ∀ r : J →₀ ℕ, (∀ j, Odd (theta j) → j ≠ a → r j ≤ 1) →
        ¬ ∃ i, Odd (theta i) ∧ 1 < r i := by
      intro r hr hcon
      obtain ⟨i, hi, hlt⟩ := hcon
      by_cases hia : i = a
      · subst hia
        exact haodd hi
      · have := hr i hi hia
        omega
    have hCsub : ∀ r : J →₀ ℕ, Finsupp.single a 1 ≤ r →
        (∀ j, Odd (theta j) → j ≠ a → r j ≤ 1) →
        fourierLeftBulkCoefficient theta a (r - Finsupp.single a 1) = (r a : ℤ) := by
      intro r hrle hr
      have h1le : 1 ≤ r a := (hsingle_le r).mp hrle
      have hsuba : (((r - Finsupp.single a 1 : J →₀ ℕ) a : ℕ) : ℤ) = (r a : ℤ) - 1 := by
        simp [Finsupp.sub_apply, Finsupp.single_eq_same, Nat.cast_sub h1le]
      rw [hC, if_neg (fun h => hnr_gen r hr ((hz_sub r hrle).mp h)), if_neg haodd,
        hsuba]
      simp
    have hσ1' : ∀ (r₁ r₂ : J →₀ ℕ), Finsupp.single a 1 ≤ r₁ →
        (-1 : ℤ) ^ bulkCrossExp theta (r₁ - Finsupp.single a 1) r₂ =
          (-1) ^ bulkCrossExp theta r₁ r₂ := by
      intro r₁ r₂ hrle
      have h1 := hσ1 r₁ r₂ (hcross1 r₁ r₂ hrle)
      rw [bulkCrossExp_single_left, if_neg haodd] at h1
      simpa using h1
    have hσ2' : ∀ (r₁ r₂ : J →₀ ℕ), Finsupp.single a 1 ≤ r₂ →
        (-1 : ℤ) ^ bulkCrossExp theta r₁ (r₂ - Finsupp.single a 1) =
          (-1) ^ bulkCrossExp theta r₁ r₂ := by
      intro r₁ r₂ hrle
      have h1 := hσ2 r₁ r₂ (hcross2 r₁ r₂ hrle)
      rw [bulkCrossExp_single_right, if_neg haodd] at h1
      simpa using h1
    have hderiv : bulkDerivSign theta a m₁ = 1 := by
      unfold bulkDerivSign
      rw [if_neg (fun h => haodd h.1)]
    have hmaZ : (m₁ a : ℤ) + (m₂ a : ℤ) = (m a : ℤ) + 1 := by exact_mod_cast hma
    rw [hCm, hderiv]
    by_cases he1 : Finsupp.single a 1 ≤ m₁ <;> by_cases he2 : Finsupp.single a 1 ≤ m₂
    · rw [if_pos he1, if_pos he2, hCsub m₁ he1 hsq1, hCsub m₂ he2 hsq2, hσ1' m₁ m₂ he1,
        hσ2' m₁ m₂ he2, ← hmaZ]
      ring
    · have hm2a0 : m₂ a = 0 := by
        have h1 : ¬ 1 ≤ m₂ a := fun h => he2 ((hsingle_le m₂).mpr h)
        omega
      have hmaZ' : (m₁ a : ℤ) = (m a : ℤ) + 1 := by
        have h2 := hmaZ
        simp [hm2a0] at h2
        exact h2
      rw [if_pos he1, if_neg he2, hCsub m₁ he1 hsq1, hσ1' m₁ m₂ he1, ← hmaZ']
      simp
      ring
    · have hm1a0 : m₁ a = 0 := by
        have h1 : ¬ 1 ≤ m₁ a := fun h => he1 ((hsingle_le m₁).mpr h)
        omega
      have hmaZ' : (m₂ a : ℤ) = (m a : ℤ) + 1 := by
        have h2 := hmaZ
        simp [hm1a0] at h2
        linarith [h2]
      rw [if_neg he1, if_pos he2, hCsub m₂ he2 hsq2, hσ2' m₁ m₂ he2, ← hmaZ']
      simp
      ring
    · have hm1a0 : m₁ a = 0 := by
        have h1 : ¬ 1 ≤ m₁ a := fun h => he1 ((hsingle_le m₁).mpr h)
        omega
      have hm2a0 : m₂ a = 0 := by
        have h1 : ¬ 1 ≤ m₂ a := fun h => he2 ((hsingle_le m₂).mpr h)
        omega
      exfalso
      omega

/-- Finiteness of pair factorisations in `A` at a fixed sum: there are only finitely
many pairs of elements of `A` summing to a given index. -/
theorem bulkPairFinite {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (s : L × (J →₀ ℕ)) :
    {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) | p.1 + p.2 = s ∧ p.1 ∈ A ∧ p.2 ∈ A}.Finite := by
  by_cases hs : s ∈ A
  · have hLs := hAfinite s hs
    have hT0 : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
        p.1 + p.2 = s ∧ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}.Finite := by
      refine Set.Finite.subset (hLs.image fun l : List (L × (J →₀ ℕ)) =>
        (l.getD 0 0, l.getD 1 0)) ?_
      rintro p ⟨hsum, hxA, hyA, hx0, hy0⟩
      refine ⟨[p.1, p.2], ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with h | h
        · rw [h]
          exact ⟨hxA, hx0⟩
        · rw [h]
          exact ⟨hyA, hy0⟩
      · simpa using hsum
      · exact Prod.ext (by simp [List.getD]) (by simp [List.getD])
    have hT : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
        p.1 + p.2 = s ∧ p.1 ∈ A ∧ p.2 ∈ A}.Finite := by
      have hfin2 : ({(0, s), (s, 0)} : Set ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)))).Finite := by
        rw [Set.finite_insert]
        exact Set.finite_singleton _
      refine Set.Finite.subset (hT0.union hfin2) ?_
      rintro p ⟨hsum, hxA, hyA⟩
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hx0 : p.1 = 0
      · have h2 : p.2 = s := by simpa [hx0] using hsum
        exact Or.inr (Or.inl (Prod.ext hx0 h2))
      · by_cases hy0 : p.2 = 0
        · have h1 : p.1 = s := by simpa [hy0] using hsum
          exact Or.inr (Or.inr (Prod.ext h1 hy0))
        · exact Or.inl ⟨hsum, hxA, hyA, hx0, hy0⟩
    exact hT
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro p ⟨hsum, hxA, hyA⟩
    exact absurd (hsum ▸ A.add_mem hxA hyA) hs

/-- Finiteness of pair factorisations in `A` at a fixed sum, for families supported
on `A`. -/
theorem bulkFamilyProd_support_finite {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (F G : (L × (J →₀ ℕ)) → ℂ)
    (hF : ∀ x, x ∉ A → F x = 0) (hG : ∀ x, x ∉ A → G x = 0)
    (u : (L × (J →₀ ℕ)) → (L × (J →₀ ℕ)) → ℂ) (s : L × (J →₀ ℕ)) :
    (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      if p.1 + p.2 = s then u p.1 p.2 * F p.1 * G p.2 else 0).Finite := by
  refine (bulkPairFinite A hAfinite s).subset ?_
  intro p hp
  rw [Function.mem_support] at hp
  by_cases hsum : p.1 + p.2 = s
  · rw [if_pos hsum] at hp
    have hFne : F p.1 ≠ 0 := fun h0 => hp (by simp [h0])
    have hGne : G p.2 ≠ 0 := fun h0 => hp (by simp [h0])
    refine ⟨hsum, ?_, ?_⟩
    · by_contra hx
      exact hFne (hF _ hx)
    · by_contra hy
      exact hGne (hG _ hy)
  · rw [if_neg hsum] at hp
    exact absurd rfl hp
/-- The left derivative is a signed derivation of the signed convolution product, at
indices whose monomial is odd-squarefree. -/
theorem bulkFamilyProd_deriv {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (F G : (L × (J →₀ ℕ)) → ℂ)
    (hF : ∀ x, x ∉ A → F x = 0) (hG : ∀ x, x ∉ A → G x = 0)
    (s : L × (J →₀ ℕ)) (hsq : ∀ j, Odd (theta j) → s.2 j ≤ 1) :
    bulkFamilyDeriv theta a (bulkFamilyProd theta F G) s =
      bulkFamilyProd theta (bulkFamilyDeriv theta a F) G s +
        bulkFamilyProdTw theta a F (bulkFamilyDeriv theta a G) s := by
  have hσne : ∀ x y : L × (J →₀ ℕ), ((bulkProdSign theta x y : ℤ) : ℂ) ≠ 0 := by
    intro x y
    rw [bulkProdSign_eq, Int.cast_pow]
    exact pow_ne_zero _ (by norm_num)
  have hfinL : (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
        (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2 else 0).Finite :=
    bulkFamilyProd_support_finite A hAfinite F G hF hG
      (fun x y => (bulkProdSign theta x y : ℂ)) _
  have hΦinj : Function.Injective
      (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) => ((p.1.1, p.1.2 + Finsupp.single a 1), p.2)) := by
    intro p q h
    dsimp only at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h2' : p.1.2 = q.1.2 := by
      ext j
      have hj := DFunLike.congr_fun h2 j
      simp only [Finsupp.add_apply] at hj
      omega
    exact Prod.ext (Prod.ext h1 h2') h3
  have hΨinj : Function.Injective
      (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) => (p.1, (p.2.1, p.2.2 + Finsupp.single a 1))) := by
    intro p q h
    dsimp only at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h3' : p.2.2 = q.2.2 := by
      ext j
      have hj := DFunLike.congr_fun h3 j
      simp only [Finsupp.add_apply] at hj
      omega
    exact Prod.ext h1 (Prod.ext h2 h3')
  have hfinR1 : (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) *
        ((fourierLeftBulkCoefficient theta a p.1.2 : ℂ) *
          F (p.1.1, p.1.2 + Finsupp.single a 1)) * G p.2 else 0).Finite := by
    refine Set.Finite.subset (s := (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      ((p.1.1, p.1.2 + Finsupp.single a 1), p.2)) ⁻¹'
      (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
          (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2 else 0)) ?_ ?_
    · exact hfinL.preimage hΦinj.injOn
    · intro p hp
      simp only [Set.mem_preimage, Function.mem_support] at hp ⊢
      by_cases hsum : p.1 + p.2 = s
      · rw [if_pos hsum] at hp
        have hDFne : (fourierLeftBulkCoefficient theta a p.1.2 : ℂ) *
            F (p.1.1, p.1.2 + Finsupp.single a 1) ≠ 0 := fun h0 => hp (by simp [h0])
        have hFne : F (p.1.1, p.1.2 + Finsupp.single a 1) ≠ 0 := fun h0 => hDFne (by simp [h0])
        have hGne : G p.2 ≠ 0 := fun h0 => hp (by simp [h0])
        have hsum' : ((p.1.1, p.1.2 + Finsupp.single a 1), p.2).1 +
            ((p.1.1, p.1.2 + Finsupp.single a 1), p.2).2 = (s.1, s.2 + Finsupp.single a 1) := by
          apply Prod.ext
          · show p.1.1 + p.2.1 = s.1
            exact congrArg Prod.fst hsum
          · show (p.1.2 + Finsupp.single a 1) + p.2.2 = s.2 + Finsupp.single a 1
            rw [add_right_comm]
            congr 1
            exact congrArg Prod.snd hsum
        rw [if_pos hsum']
        exact mul_ne_zero (mul_ne_zero (hσne _ _) hFne) hGne
      · rw [if_neg hsum] at hp
        exact absurd rfl hp
  have hfinR2 : (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      if p.1 + p.2 = s then (bulkDerivSign theta a p.1.2 : ℂ) *
        (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
        ((fourierLeftBulkCoefficient theta a p.2.2 : ℂ) *
          G (p.2.1, p.2.2 + Finsupp.single a 1)) else 0).Finite := by
    refine Set.Finite.subset (s := (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      (p.1, (p.2.1, p.2.2 + Finsupp.single a 1))) ⁻¹'
      (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
          (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2 else 0)) ?_ ?_
    · exact hfinL.preimage hΨinj.injOn
    · intro p hp
      simp only [Set.mem_preimage, Function.mem_support] at hp ⊢
      by_cases hsum : p.1 + p.2 = s
      · rw [if_pos hsum] at hp
        have hDGne : (fourierLeftBulkCoefficient theta a p.2.2 : ℂ) *
            G (p.2.1, p.2.2 + Finsupp.single a 1) ≠ 0 := fun h0 => hp (by simp [h0])
        have hGne : G (p.2.1, p.2.2 + Finsupp.single a 1) ≠ 0 := fun h0 => hDGne (by simp [h0])
        have hFne : F p.1 ≠ 0 := fun h0 => hp (by simp [h0])
        have hsum' : (p.1, (p.2.1, p.2.2 + Finsupp.single a 1)).1 +
            (p.1, (p.2.1, p.2.2 + Finsupp.single a 1)).2 = (s.1, s.2 + Finsupp.single a 1) := by
          apply Prod.ext
          · show p.1.1 + p.2.1 = s.1
            exact congrArg Prod.fst hsum
          · show p.1.2 + (p.2.2 + Finsupp.single a 1) = s.2 + Finsupp.single a 1
            rw [← add_assoc]
            congr 1
            exact congrArg Prod.snd hsum
        rw [if_pos hsum']
        exact mul_ne_zero (mul_ne_zero (hσne _ _) hFne) hGne
      · rw [if_neg hsum] at hp
        exact absurd rfl hp
  set hit1 : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) → ℂ := fun p =>
    if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
      (if Finsupp.single a 1 ≤ p.1.2 then
        (bulkProdSign theta (p.1.1, p.1.2 - Finsupp.single a 1) p.2 : ℂ) *
          ((fourierLeftBulkCoefficient theta a (p.1.2 - Finsupp.single a 1) : ℂ) * F p.1) *
          G p.2
       else 0)
    else 0 with hhit1
  set hit2 : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) → ℂ := fun p =>
    if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
      (bulkDerivSign theta a p.1.2 : ℂ) *
        ((if Finsupp.single a 1 ≤ p.2.2 then
          (bulkProdSign theta p.1 (p.2.1, p.2.2 - Finsupp.single a 1) : ℂ) *
            ((fourierLeftBulkCoefficient theta a (p.2.2 - Finsupp.single a 1) : ℂ) * G p.2)
         else 0) * F p.1)
    else 0 with hhit2
  have hhit1p : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), hit1 p =
      (if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
        (if Finsupp.single a 1 ≤ p.1.2 then
          (bulkProdSign theta (p.1.1, p.1.2 - Finsupp.single a 1) p.2 : ℂ) *
            ((fourierLeftBulkCoefficient theta a (p.1.2 - Finsupp.single a 1) : ℂ) * F p.1) *
            G p.2
         else 0)
      else 0) := fun p => rfl
  have hhit2p : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), hit2 p =
      (if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
        (bulkDerivSign theta a p.1.2 : ℂ) *
          ((if Finsupp.single a 1 ≤ p.2.2 then
            (bulkProdSign theta p.1 (p.2.1, p.2.2 - Finsupp.single a 1) : ℂ) *
              ((fourierLeftBulkCoefficient theta a (p.2.2 - Finsupp.single a 1) : ℂ) * G p.2)
           else 0) * F p.1)
      else 0) := fun p => rfl
  have hsplit : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (fourierLeftBulkCoefficient theta a s.2 : ℂ) *
        (if p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1) then
          (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * G p.2 else 0) = hit1 p + hit2 p := by
    intro p
    by_cases hsum : p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1)
    · have hm2 : p.1.2 + p.2.2 = s.2 + Finsupp.single a 1 := congrArg Prod.snd hsum
      have hpair := bulkDeriv_pair theta a s.2 p.1.2 p.2.2 hm2 hsq
      have hσ : (bulkProdSign theta p.1 p.2 : ℂ) =
          (((-1) ^ bulkCrossExp theta p.1.2 p.2.2 : ℤ) : ℂ) := by
        exact congrArg (fun z : ℤ => (z : ℂ)) (bulkProdSign_eq theta p.1 p.2)
      have hσ1r : (bulkProdSign theta (p.1.1, p.1.2 - Finsupp.single a 1) p.2 : ℂ) =
          (((-1) ^ bulkCrossExp theta (p.1.2 - Finsupp.single a 1) p.2.2 : ℤ) : ℂ) := by
        exact congrArg (fun z : ℤ => (z : ℂ)) (bulkProdSign_eq theta (p.1.1, p.1.2 - Finsupp.single a 1) p.2)
      have hσ2r : (bulkProdSign theta p.1 (p.2.1, p.2.2 - Finsupp.single a 1) : ℂ) =
          (((-1) ^ bulkCrossExp theta p.1.2 (p.2.2 - Finsupp.single a 1) : ℤ) : ℂ) := by
        exact congrArg (fun z : ℤ => (z : ℂ)) (bulkProdSign_eq theta p.1 (p.2.1, p.2.2 - Finsupp.single a 1))
      rw [hhit1p, hhit2p, if_pos hsum, if_pos hsum, if_pos hsum]
      split_ifs at hpair ⊢ with he1 he2 he1 he2 he1 he2 he1 he2
      all_goals
        have hcast := congrArg (fun z : ℤ => (z : ℂ) * F p.1 * G p.2) hpair
        push_cast at hcast
        simp only [hσ, hσ1r, hσ2r]
        push_cast
        linear_combination hcast
    · rw [hhit1p, hhit2p, if_neg hsum, if_neg hsum, if_neg hsum]
      simp
  have hhit1fin : (Function.support hit1).Finite := by
    refine Set.Finite.subset hfinL ?_
    intro p hp
    rw [Function.mem_support] at hp ⊢
    by_cases hsum : p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1)
    · rw [if_pos hsum]
      rw [hhit1p, if_pos hsum] at hp
      by_cases he1 : Finsupp.single a 1 ≤ p.1.2
      · rw [if_pos he1] at hp
        have hFne : F p.1 ≠ 0 := fun h0 => hp (by simp [h0])
        have hGne : G p.2 ≠ 0 := fun h0 => hp (by simp [h0])
        exact mul_ne_zero (mul_ne_zero (hσne _ _) hFne) hGne
      · rw [if_neg he1] at hp
        exact absurd rfl hp
    · rw [hhit1p, if_neg hsum] at hp
      exact absurd rfl hp
  have hhit2fin : (Function.support hit2).Finite := by
    refine Set.Finite.subset hfinL ?_
    intro p hp
    rw [Function.mem_support] at hp ⊢
    by_cases hsum : p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1)
    · rw [if_pos hsum]
      rw [hhit2p, if_pos hsum] at hp
      by_cases he2 : Finsupp.single a 1 ≤ p.2.2
      · rw [if_pos he2] at hp
        have hFne : F p.1 ≠ 0 := fun h0 => hp (by simp [h0])
        have hGne : G p.2 ≠ 0 := fun h0 => hp (by simp [h0])
        exact mul_ne_zero (mul_ne_zero (hσne _ _) hFne) hGne
      · rw [if_neg he2] at hp
        simp at hp
    · rw [hhit2p, if_neg hsum] at hp
      exact absurd rfl hp
  have hcancel : ∀ r : J →₀ ℕ, (r + Finsupp.single a 1) - Finsupp.single a 1 = r := by
    intro r
    ext j
    show (r j + (Finsupp.single a 1) j) - (Finsupp.single a 1) j = r j
    omega
  have hsubcancel : ∀ r : J →₀ ℕ, Finsupp.single a 1 ≤ r →
      (r - Finsupp.single a 1) + Finsupp.single a 1 = r := by
    intro r hr
    ext j
    show (r j - (Finsupp.single a 1) j) + (Finsupp.single a 1) j = r j
    have hj1 := hr j
    omega
  have hreindex1 : (∑ᶠ p, hit1 p) =
      ∑ᶠ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), (if q.1 + q.2 = s then (bulkProdSign theta q.1 q.2 : ℂ) *
        ((fourierLeftBulkCoefficient theta a q.1.2 : ℂ) *
          F (q.1.1, q.1.2 + Finsupp.single a 1)) * G q.2 else 0) := by
    have hΦ : ∀ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        hit1 ((q.1.1, q.1.2 + Finsupp.single a 1), q.2) =
          (if q.1 + q.2 = s then (bulkProdSign theta q.1 q.2 : ℂ) *
            ((fourierLeftBulkCoefficient theta a q.1.2 : ℂ) *
              F (q.1.1, q.1.2 + Finsupp.single a 1)) * G q.2 else 0) := by
      intro q
      by_cases hsum : q.1 + q.2 = s
      · have hsum' : ((q.1.1, q.1.2 + Finsupp.single a 1), q.2).1 +
            ((q.1.1, q.1.2 + Finsupp.single a 1), q.2).2 = (s.1, s.2 + Finsupp.single a 1) := by
          apply Prod.ext
          · show q.1.1 + q.2.1 = s.1
            exact congrArg Prod.fst hsum
          · show (q.1.2 + Finsupp.single a 1) + q.2.2 = s.2 + Finsupp.single a 1
            rw [add_right_comm]
            congr 1
            exact congrArg Prod.snd hsum
        have he1 : Finsupp.single a 1 ≤ ((q.1.1, q.1.2 + Finsupp.single a 1), q.2).1.2 := by
          intro j
          show (Finsupp.single a 1) j ≤ ((q.1.2 + Finsupp.single a 1 : J →₀ ℕ) j)
          simp only [Finsupp.add_apply]
          omega
        rw [hhit1p, if_pos hsum', if_pos he1, if_pos hsum, hcancel q.1.2,
          show (q.1.1, q.1.2) = q.1 from Prod.ext rfl rfl]
      · have hsum' : ¬ (((q.1.1, q.1.2 + Finsupp.single a 1), q.2).1 +
            ((q.1.1, q.1.2 + Finsupp.single a 1), q.2).2 = (s.1, s.2 + Finsupp.single a 1)) := by
          intro hh
          apply hsum
          apply Prod.ext
          · show q.1.1 + q.2.1 = s.1
            exact congrArg Prod.fst hh
          · have h2 : (q.1.2 + Finsupp.single a 1) + q.2.2 = s.2 + Finsupp.single a 1 :=
              congrArg Prod.snd hh
            ext j
            show q.1.2 j + q.2.2 j = s.2 j
            have hj := DFunLike.congr_fun h2 j
            simp only [Finsupp.add_apply] at hj
            omega
        rw [hhit1p, if_neg hsum', if_neg hsum]
    have hsupp1 : Function.support hit1 ⊆ {p | Finsupp.single a 1 ≤ p.1.2} := by
      intro p hp
      rw [Function.mem_support] at hp
      by_cases hsum : p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1)
      · rw [hhit1p, if_pos hsum] at hp
        by_cases he1 : Finsupp.single a 1 ≤ p.1.2
        · exact he1
        · rw [if_neg he1] at hp
          exact absurd rfl hp
      · rw [hhit1p, if_neg hsum] at hp
        exact absurd rfl hp
    let hequiv : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ≃
        {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) // Finsupp.single a 1 ≤ p.1.2} := {
      toFun := fun q => ⟨((q.1.1, q.1.2 + Finsupp.single a 1), q.2), by
        intro j
        show (Finsupp.single a 1) j ≤ ((q.1.2 + Finsupp.single a 1 : J →₀ ℕ) j)
        simp only [Finsupp.add_apply]
        omega⟩
      invFun := fun p => ((p.1.1.1, p.1.1.2 - Finsupp.single a 1), p.1.2)
      left_inv := fun q => Prod.ext (Prod.ext rfl (hcancel q.1.2)) rfl
      right_inv := fun p => by
        apply Subtype.ext
        show ((p.1.1.1, (p.1.1.2 - Finsupp.single a 1) + Finsupp.single a 1), p.1.2) = p.1
        exact Prod.ext (Prod.ext rfl (hsubcancel p.1.1.2 p.2)) rfl }
    calc (∑ᶠ p, hit1 p) = ∑ᶠ p ∈ {p | Finsupp.single a 1 ≤ p.1.2}, hit1 p := by
          rw [finsum_mem_def]
          refine finsum_congr fun p => ?_
          by_cases hp : p ∈ {p | Finsupp.single a 1 ≤ p.1.2}
          · exact (Set.indicator_of_mem hp hit1).symm
          · have hp0 : hit1 p = 0 := by
              by_contra hh
              exact hp (hsupp1 (Function.mem_support.mpr hh))
            rw [Set.indicator_of_notMem hp, hp0]
      _ = ∑ᶠ p : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) // Finsupp.single a 1 ≤ p.1.2}, hit1 p.1 :=
          (finsum_set_coe_eq_finsum_mem _).symm
      _ = ∑ᶠ q, hit1 (hequiv q).1 := (finsum_comp_equiv hequiv).symm
      _ = ∑ᶠ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), (if q.1 + q.2 = s then (bulkProdSign theta q.1 q.2 : ℂ) *
            ((fourierLeftBulkCoefficient theta a q.1.2 : ℂ) *
              F (q.1.1, q.1.2 + Finsupp.single a 1)) * G q.2 else 0) :=
          finsum_congr fun q => hΦ q
  have hreindex2 : (∑ᶠ p, hit2 p) =
      ∑ᶠ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), (if q.1 + q.2 = s then (bulkDerivSign theta a q.1.2 : ℂ) *
        (bulkProdSign theta q.1 q.2 : ℂ) * F q.1 *
        ((fourierLeftBulkCoefficient theta a q.2.2 : ℂ) *
          G (q.2.1, q.2.2 + Finsupp.single a 1)) else 0) := by
    have hΨ : ∀ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        hit2 (q.1, (q.2.1, q.2.2 + Finsupp.single a 1)) =
          (if q.1 + q.2 = s then (bulkDerivSign theta a q.1.2 : ℂ) *
            (bulkProdSign theta q.1 q.2 : ℂ) * F q.1 *
            ((fourierLeftBulkCoefficient theta a q.2.2 : ℂ) *
              G (q.2.1, q.2.2 + Finsupp.single a 1)) else 0) := by
      intro q
      by_cases hsum : q.1 + q.2 = s
      · have hsum' : (q.1, (q.2.1, q.2.2 + Finsupp.single a 1)).1 +
            (q.1, (q.2.1, q.2.2 + Finsupp.single a 1)).2 = (s.1, s.2 + Finsupp.single a 1) := by
          apply Prod.ext
          · show q.1.1 + q.2.1 = s.1
            exact congrArg Prod.fst hsum
          · show q.1.2 + (q.2.2 + Finsupp.single a 1) = s.2 + Finsupp.single a 1
            rw [← add_assoc]
            congr 1
            exact congrArg Prod.snd hsum
        have he2 : Finsupp.single a 1 ≤ (q.1, (q.2.1, q.2.2 + Finsupp.single a 1)).2.2 := by
          intro j
          show (Finsupp.single a 1) j ≤ ((q.2.2 + Finsupp.single a 1 : J →₀ ℕ) j)
          simp only [Finsupp.add_apply]
          omega
        rw [hhit2p, if_pos hsum', if_pos he2, if_pos hsum, hcancel q.2.2,
          show (q.2.1, q.2.2) = q.2 from Prod.ext rfl rfl]
        ring
      · have hsum' : ¬ ((q.1, (q.2.1, q.2.2 + Finsupp.single a 1)).1 +
            (q.1, (q.2.1, q.2.2 + Finsupp.single a 1)).2 = (s.1, s.2 + Finsupp.single a 1)) := by
          intro hh
          apply hsum
          apply Prod.ext
          · show q.1.1 + q.2.1 = s.1
            exact congrArg Prod.fst hh
          · have h2 : q.1.2 + (q.2.2 + Finsupp.single a 1) = s.2 + Finsupp.single a 1 :=
              congrArg Prod.snd hh
            ext j
            show q.1.2 j + q.2.2 j = s.2 j
            have hj := DFunLike.congr_fun h2 j
            simp only [Finsupp.add_apply] at hj
            omega
        rw [hhit2p, if_neg hsum', if_neg hsum]
    have hsupp2 : Function.support hit2 ⊆ {p | Finsupp.single a 1 ≤ p.2.2} := by
      intro p hp
      rw [Function.mem_support] at hp
      by_cases hsum : p.1 + p.2 = (s.1, s.2 + Finsupp.single a 1)
      · rw [hhit2p, if_pos hsum] at hp
        by_cases he2 : Finsupp.single a 1 ≤ p.2.2
        · exact he2
        · rw [if_neg he2] at hp
          simp at hp
      · rw [hhit2p, if_neg hsum] at hp
        exact absurd rfl hp
    let hequiv : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ≃
        {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) // Finsupp.single a 1 ≤ p.2.2} := {
      toFun := fun q => ⟨(q.1, (q.2.1, q.2.2 + Finsupp.single a 1)), by
        intro j
        show (Finsupp.single a 1) j ≤ ((q.2.2 + Finsupp.single a 1 : J →₀ ℕ) j)
        simp only [Finsupp.add_apply]
        omega⟩
      invFun := fun p => (p.1.1, (p.1.2.1, p.1.2.2 - Finsupp.single a 1))
      left_inv := fun q => Prod.ext rfl (Prod.ext rfl (hcancel q.2.2))
      right_inv := fun p => by
        apply Subtype.ext
        show (p.1.1, (p.1.2.1, (p.1.2.2 - Finsupp.single a 1) + Finsupp.single a 1)) = p.1
        exact Prod.ext rfl (Prod.ext rfl (hsubcancel p.1.2.2 p.2)) }
    calc (∑ᶠ p, hit2 p) = ∑ᶠ p ∈ {p | Finsupp.single a 1 ≤ p.2.2}, hit2 p := by
          rw [finsum_mem_def]
          refine finsum_congr fun p => ?_
          by_cases hp : p ∈ {p | Finsupp.single a 1 ≤ p.2.2}
          · exact (Set.indicator_of_mem hp hit2).symm
          · have hp0 : hit2 p = 0 := by
              by_contra hh
              exact hp (hsupp2 (Function.mem_support.mpr hh))
            rw [Set.indicator_of_notMem hp, hp0]
      _ = ∑ᶠ p : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) // Finsupp.single a 1 ≤ p.2.2}, hit2 p.1 :=
          (finsum_set_coe_eq_finsum_mem _).symm
      _ = ∑ᶠ q, hit2 (hequiv q).1 := (finsum_comp_equiv hequiv).symm
      _ = ∑ᶠ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), (if q.1 + q.2 = s then (bulkDerivSign theta a q.1.2 : ℂ) *
            (bulkProdSign theta q.1 q.2 : ℂ) * F q.1 *
            ((fourierLeftBulkCoefficient theta a q.2.2 : ℂ) *
              G (q.2.1, q.2.2 + Finsupp.single a 1)) else 0) :=
          finsum_congr fun q => hΨ q
  simp only [bulkFamilyDeriv, bulkFamilyProd, bulkFamilyProdTw]
  rw [mul_finsum, ← hreindex1, ← hreindex2, ← finsum_add_distrib hhit1fin hhit2fin]
  exact finsum_congr hsplit

/-- Iterated signed convolution product of a list of families, by recursion on the
list (unit family `δ₀` for the empty list). -/
noncomputable def bulkFamilyProdList {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) : List ((L × (J →₀ ℕ)) → ℂ) → (L × (J →₀ ℕ)) → ℂ
  | [] => fun s => if s = 0 then 1 else 0
  | F :: Fs => bulkFamilyProd theta F (bulkFamilyProdList theta Fs)

/-- The derivative of an iterated product, defined recursively along the list with the
twisted product for the tail. -/
noncomputable def bulkFamilyProdListDeriv {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) : List ((L × (J →₀ ℕ)) → ℂ) → (L × (J →₀ ℕ)) → ℂ
  | [] => fun _ => 0
  | F :: Fs => fun s => bulkFamilyProd theta (bulkFamilyDeriv theta a F)
        (bulkFamilyProdList theta Fs) s +
      bulkFamilyProdTw theta a F (bulkFamilyProdListDeriv theta a Fs) s

/-- An iterated product of families supported on `A` is supported on `A`. -/
theorem bulkFamilyProdList_support {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (Fs : List ((L × (J →₀ ℕ)) → ℂ))
    (hFs : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0) :
    ∀ s, s ∉ A → bulkFamilyProdList theta Fs s = 0 := by
  induction Fs with
  | nil =>
    intro s hs
    have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ A.zero_mem)
    show (if s = 0 then (1 : ℂ) else 0) = 0
    rw [if_neg hs0]
  | cons F Fs ih =>
    intro s hs
    have hF : ∀ x, x ∉ A → F x = 0 := hFs F (by simp)
    have hFs' : ∀ G ∈ Fs, ∀ x, x ∉ A → G x = 0 :=
      fun G hG => hFs G (List.mem_cons_of_mem F hG)
    show (∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), if p.1 + p.2 = s then
      (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 * (bulkFamilyProdList theta Fs p.2) else 0) = 0
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    by_cases hsum : p.1 + p.2 = s
    · rw [if_pos hsum]
      by_cases hp1 : p.1 ∈ A
      · have hp2 : p.2 ∉ A := fun h2 => hs (hsum ▸ A.add_mem hp1 h2)
        rw [ih hFs' p.2 hp2]
        simp
      · rw [hF p.1 hp1]
        simp
    · rw [if_neg hsum]

/-- The left derivative of an iterated product is the recursively defined derivative
family, at odd-squarefree indices. -/
theorem bulkFamilyDeriv_prodList {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (Fs : List ((L × (J →₀ ℕ)) → ℂ))
    (hFs : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0) :
    ∀ s, (∀ j, Odd (theta j) → s.2 j ≤ 1) →
      bulkFamilyDeriv theta a (bulkFamilyProdList theta Fs) s =
        bulkFamilyProdListDeriv theta a Fs s := by
  induction Fs with
  | nil =>
    intro s _
    have hne : (s.1, s.2 + Finsupp.single a 1) ≠ 0 := by
      intro hh
      have h2 := congrArg (fun t : L × (J →₀ ℕ) => t.2 a) hh
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Prod.snd_zero,
        Finsupp.zero_apply] at h2
      omega
    show (fourierLeftBulkCoefficient theta a s.2 : ℂ) *
      (if (s.1, s.2 + Finsupp.single a 1) = 0 then (1 : ℂ) else 0) = 0
    rw [if_neg hne]
    simp
  | cons F Fs ih =>
    intro s hsq
    have hF : ∀ x, x ∉ A → F x = 0 := hFs F (by simp)
    have hFs' : ∀ G ∈ Fs, ∀ x, x ∉ A → G x = 0 :=
      fun G hG => hFs G (List.mem_cons_of_mem F hG)
    have hsuppFs : ∀ x, x ∉ A → bulkFamilyProdList theta Fs x = 0 :=
      bulkFamilyProdList_support theta A Fs hFs'
    calc bulkFamilyDeriv theta a (bulkFamilyProdList theta (F :: Fs)) s
        = bulkFamilyProd theta (bulkFamilyDeriv theta a F) (bulkFamilyProdList theta Fs) s +
            bulkFamilyProdTw theta a F
              (bulkFamilyDeriv theta a (bulkFamilyProdList theta Fs)) s := by
          show bulkFamilyDeriv theta a (bulkFamilyProd theta F (bulkFamilyProdList theta Fs)) s = _
          exact bulkFamilyProd_deriv theta a A hAfinite F (bulkFamilyProdList theta Fs)
            hF hsuppFs s hsq
      _ = bulkFamilyProdListDeriv theta a (F :: Fs) s := by
          show _ = bulkFamilyProd theta (bulkFamilyDeriv theta a F)
              (bulkFamilyProdList theta Fs) s +
            bulkFamilyProdTw theta a F (bulkFamilyProdListDeriv theta a Fs) s
          congr 1
          show (∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), if p.1 + p.2 = s then
              (bulkDerivSign theta a p.1.2 : ℂ) * (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                (bulkFamilyDeriv theta a (bulkFamilyProdList theta Fs) p.2) else 0) =
            (∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), if p.1 + p.2 = s then
              (bulkDerivSign theta a p.1.2 : ℂ) * (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                (bulkFamilyProdListDeriv theta a Fs p.2) else 0)
          refine finsum_congr fun p => ?_
          by_cases hsum : p.1 + p.2 = s
          · rw [if_pos hsum, if_pos hsum]
            have hsq2 : ∀ j, Odd (theta j) → p.2.2 j ≤ 1 := by
              intro j hj
              have hle := hsq j hj
              have h2 : p.1.2 j + p.2.2 j = s.2 j :=
                DFunLike.congr_fun (congrArg Prod.snd hsum) j
              omega
            rw [ih hFs' p.2 hsq2]
          · rw [if_neg hsum, if_neg hsum]

end HodgeAtoms
