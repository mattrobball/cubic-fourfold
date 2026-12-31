module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.word_link
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

section

variable {L J I D : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (a : J)

local notation "ℓ" => bulkLift θ A hA (Finsupp.single a 1)

/-- The odd degree of a family of fixed parity after a left derivative. -/
theorem bulkFamilyDeriv_parity (F : L × (J →₀ ℕ) → ℂ) (q : ℤ)
    (hF : ∀ s, F s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd q)) (s : L × (J →₀ ℕ))
    (hs : bulkFamilyDeriv θ a F s ≠ 0) : Odd (bulkOddExp θ s.2) ↔ Odd (θ a + q) := by
  rw [bulkFamilyDeriv_def] at hs
  have h1 := hF _ (right_ne_zero_of_mul hs)
  have h2 : bulkOddExp θ (Finsupp.single a 1) = if Odd (θ a) then 1 else 0 := by
    rw [bulkOddExp_def, Finsupp.sum_single_index (by split_ifs <;> rfl)]
  rw [show (s.1, s.2 + Finsupp.single a 1).2 = s.2 + Finsupp.single a 1 from rfl, bulkOddExp_add,
    h2] at h1
  by_cases ha : Odd (θ a)
  · rw [if_pos ha, Nat.odd_add_one] at h1
    rw [Int.odd_add, iff_true_left ha, ← Int.not_odd_iff_even, ← h1, not_not]
  · rw [if_neg ha, add_zero] at h1
    rw [h1, Int.odd_add, iff_false_left ha, Int.not_even_iff_odd]

/-- The lifted letters commute up to the sign of their parities. -/
theorem bulkLift_letters_comm (c₀ : J →₀ ℕ) (ϑ : I → ℤ) (x : I → L × (J →₀ ℕ) → ℂ)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i))) (i j : I) :
    bulkLift θ A hA c₀ 0 (x i) * bulkLift θ A hA c₀ 0 (x j) = superSwapSign ϑ i j • (bulkLift θ A hA c₀ 0 (x j) * bulkLift θ A hA c₀ 0 (x i)) := by
  have hlift : ∀ i s, (bulkLift θ A hA c₀ 0 (x i)).coeff s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)) := by
    intro i s hs
    refine hpar i (s.1.1, s.2) fun h0 => hs ?_
    rw [bulkLift_coeff, h0, ite_self]
  rw [superSwapSign_def]
  exact bulkSeries_mul_comm θ A hA _ _ _ (ϑ i) (ϑ j) (hlift i) (hlift j)

/-- A lifted letter commutes with a lifted derivative of a letter up to the sign of the parities. -/
theorem bulkLift_letter_deriv_comm (ϑ : I → ℤ) (x : I → L × (J →₀ ℕ) → ℂ)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i))) (i j : I) :
    ℓ 0 (x i) * ℓ 1 (bulkFamilyDeriv θ a (x j)) =
      (if Odd (ϑ i) ∧ Odd (θ a + ϑ j) then (-1 : ℂ) else 1) •
        (ℓ 1 (bulkFamilyDeriv θ a (x j)) * ℓ 0 (x i)) := by
  refine bulkSeries_mul_comm θ A hA _ _ _ (ϑ i) (θ a + ϑ j) (fun s hs => ?_) fun s hs => ?_
  · refine hpar i (s.1.1, s.2) fun h0 => hs ?_
    rw [bulkLift_coeff, h0, ite_self]
  · refine bulkFamilyDeriv_parity θ a (x j) (ϑ j) (hpar j) (s.1.1, s.2) fun h0 => hs ?_
    rw [bulkLift_coeff, h0, ite_self]

variable [Zero D] (e : D → L) (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ)

local notation "𝒳" => bulkClassMonomial θ A hA (Finsupp.single a 1) e χ x

/-- The coefficients of a grouped word whose head family is supported on `A` after a shift by
`n • c`: the class monomial times the lifted head family. -/
theorem bulkGrouped_coeff_shift (c : J →₀ ℕ) (n : ℕ) (he : ∀ d, (e d, 0) ∈ A)
    (hx : ∀ i s, s ∉ A → x i s = 0)
    (F : L × (J →₀ ℕ) → ℂ) (hF : ∀ s, (s.1, s.2 + n • c) ∉ A → F s = 0)
    (d : D) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    χ d * bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x) (l - e d, m) =
      (bulkLift θ A hA c n F * bulkClassMonomial θ A hA c e χ x (d, P)).coeff ((l, n), m) := by
  have hw : ∀ G ∈ (P.toMultiset.sort (· ≤ ·)).map x, ∀ s, s ∉ A → G s = 0 := by
    intro G hG s hs
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
    exact hx j s hs
  have hw0 : ∀ s : L × (J →₀ ℕ), (s.1, s.2 + 0 • c) ∉ A →
      bulkFamilyProdList θ ((P.toMultiset.sort (· ≤ ·)).map x) s = 0 := by
    intro s hs
    rw [zero_smul, add_zero] at hs
    exact bulkFamilyProdList_support θ A _ hw s hs
  have h1 := bulkLift_mul θ A hA c n 0 F _ hF hw0
  have h2 := bulkFamilyProd_support θ A c n 0 F _ hF hw0
  rw [bulkFamilyProdList_cons, bulkClassMonomial_def, ← mul_assoc, bulkClass_mul_comm, mul_assoc,
    superMonomial_def, ← bulkClass_lift_coeff θ A hA c e χ he (n + 0) _ h2 d l m hm,
    ← h1, ← bulkLift_prodList θ A hA _ _ hw, List.map_map]
  rfl

/-- The coefficient of the product of a family with a word, for a family supported in the shift. -/
theorem bulkGrouped_coeff (he : ∀ d, (e d, 0) ∈ A) (hx : ∀ i s, s ∉ A → x i s = 0)
    (F : L × (J →₀ ℕ) → ℂ) (hF : ∀ s, (s.1, s.2 + 1 • Finsupp.single a 1) ∉ A → F s = 0)
    (d : D) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    χ d * bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x) (l - e d, m) =
      (ℓ 1 F * 𝒳 (d, P)).coeff ((l, 1), m) :=
  bulkGrouped_coeff_shift θ A hA e χ x (Finsupp.single a 1) 1 he hx F hF d P l m hm

/-- The coefficients of the derivative of a word: the derivative of the first factor, and the
derivatives of the letters, each moved to the front of the monomial. -/
theorem bulkDeriv_coeff [Fintype I] (ϑ : I → ℤ) (he : ∀ d, (e d, 0) ∈ A)
    (hx : ∀ i s, s ∉ A → x i s = 0)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (F : L × (J →₀ ℕ) → ℂ) (hF : ∀ s, s ∉ A → F s = 0)
    (d : D) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    χ d * ((fourierLeftBulkCoefficient θ a m : ℂ) *
        bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x)
          (l - e d, m + Finsupp.single a 1)) =
      (ℓ 1 (bulkFamilyDeriv θ a F) * 𝒳 (d, P)).coeff ((l, 1), m) +
        if ∀ i, Odd (ϑ i) → P i ≤ 1 then ∑ j, superDerivCoeff ϑ P j *
          (ℓ 0 (fun s => (bulkDerivSign θ a s.2 : ℂ) * F s) * ℓ 1 (bulkFamilyDeriv θ a (x j)) *
            𝒳 (d, P - Finsupp.single j 1)).coeff ((l, 1), m) else 0 := by
  have hw : ∀ G ∈ (P.toMultiset.sort (· ≤ ·)).map x, ∀ s, s ∉ A → G s = 0 := by
    intro G hG s hs
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
    exact hx j s hs
  have hFs : ∀ G ∈ F :: (P.toMultiset.sort (· ≤ ·)).map x, ∀ s, s ∉ A → G s = 0 := by
    intro G hG
    rcases List.mem_cons.mp hG with rfl | hG
    · exact hF
    · exact hw G hG
  have hword : ((P.toMultiset.sort (· ≤ ·)).map x).map (ℓ 0) =
      (P.toMultiset.sort (· ≤ ·)).map fun i => ℓ 0 (x i) := List.map_map
  by_cases hP : ∀ i, Odd (ϑ i) → P i ≤ 1
  · rw [if_pos hP]
    have h0 : (fourierLeftBulkCoefficient θ a m : ℂ) *
        bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x)
          (l - e d, m + Finsupp.single a 1) =
        bulkFamilyProdListDeriv θ a (F :: (P.toMultiset.sort (· ≤ ·)).map x) (l - e d, m) :=
      (bulkFamilyDeriv_def θ a _ (l - e d, m)).symm.trans
        (bulkFamilyDeriv_prodList θ a A hA _ hFs (l - e d, m) hm)
    have h1 := superMonomialDeriv_eq ϑ (fun i => ℓ 0 (x i))
      (bulkLift_letters_comm θ A hA (Finsupp.single a 1) ϑ x hpar) (θ a)
      (fun i => ℓ 1 (bulkFamilyDeriv θ a (x i))) (bulkLift_letter_deriv_comm θ A hA a ϑ x hpar) P hP
    rw [superMonomialDeriv_def] at h1
    rw [h0, ← bulkClass_lift_coeff θ A hA (Finsupp.single a 1) e χ he 1 _
        (bulkFamilyProdListDeriv_support θ A a _ hFs) d l m hm,
      bulkLift_prodListDeriv_cons θ A hA a F _ hF hw, hword,
      bulkLift_word_deriv θ A hA a ϑ x hx hpar, h1, mul_add, TwistSeries.coeff_add]
    congr 1
    · rw [bulkClassMonomial_def, ← mul_assoc, ← mul_assoc, bulkClass_mul_comm, superMonomial_def]
    · rw [← mul_assoc, ← bulkClass_mul_comm, mul_assoc, Finset.mul_sum, Finset.mul_sum,
        ← TwistSeries.coeffHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TwistSeries.coeffHom_apply, mul_smul_comm, mul_smul_comm, TwistSeries.coeff_smul]
      congr 2
      rw [bulkClassMonomial_def, ← mul_assoc (bulkClass θ A hA _ e χ d), ← bulkClass_mul_comm,
        mul_assoc, mul_assoc]
  · rw [if_neg hP, add_zero]
    obtain ⟨i, hi, hPi⟩ : ∃ i, Odd (ϑ i) ∧ 1 < P i := by
      by_contra hne
      exact hP fun i hi => not_lt.mp fun hlt => hne ⟨i, hi, hlt⟩
    have hX := superMonomial_eq_zero ϑ (fun i => ℓ 0 (x i))
      (bulkLift_letters_comm θ A hA (Finsupp.single a 1) ϑ x hpar) P i hi hPi
    rw [bulkClassMonomial_def, hX, mul_zero, mul_zero, TwistSeries.coeff_zero]
    by_cases hma : ∀ j, Odd (θ j) → (m + Finsupp.single a 1 : J →₀ ℕ) j ≤ 1
    · have h2 : bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x)
          (l - e d, m + Finsupp.single a 1) = 0 := by
        rw [← bulkLift_coeff_eq θ A hA (Finsupp.single a 1) 0
            (bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x)) (fun s hs => ?_) _ _ hma,
          ← bulkLift_prodList θ A hA _ _ hFs, List.map_cons, List.prod_cons, hword,
          ← superMonomial_def, hX, mul_zero, TwistSeries.coeff_zero]
        rw [zero_smul, add_zero] at hs
        exact bulkFamilyProdList_support θ A _ hFs s hs
      rw [h2, mul_zero, mul_zero]
    · have h2 : fourierLeftBulkCoefficient θ a m = 0 := by
        rw [fourierLeftBulkCoefficient_def]
        refine if_pos ?_
        by_contra hne
        refine hma fun j hj => not_lt.mp fun hlt => hne ⟨j, hj, ?_⟩
        rwa [Finsupp.add_apply] at hlt
      rw [h2, Int.cast_zero, zero_mul, mul_zero]

variable (w : ℕ → I → L × (J →₀ ℕ) → ℂ) (Q : I → I → D × (I →₀ ℕ) → I → ℂ)

/-- The product part of the new value: the series of the derivative of `τ` multiplied with the
values `w`, with structure constants `Q`. -/
def bulkProductSeries (k : ℕ) (o : I) :
    TwistSeries (bulkTwist θ A hA (Finsupp.single a 1)) where
  coeff s := ∑ᶠ q : I × I × (D × (I →₀ ℕ)), Q q.2.1 q.1 q.2.2 o *
    (ℓ 0 (fun s => (bulkDerivSign θ a s.2 : ℂ) * w k q.1 s) *
      ℓ 1 (bulkFamilyDeriv θ a (x q.2.1)) * 𝒳 q.2.2).coeff s
  coeff_eq_zero s h := (finsum_congr fun q => by
    rw [TwistSeries.coeff_eq_zero _ s h, mul_zero]).trans finsum_zero

theorem bulkProductSeries_coeff (k : ℕ) (o : I) (s : (L × ℕ) × (J →₀ ℕ)) :
    (bulkProductSeries θ A hA a e χ x w Q k o).coeff s =
      ∑ᶠ q : I × I × (D × (I →₀ ℕ)), Q q.2.1 q.1 q.2.2 o *
        (ℓ 0 (fun s => (bulkDerivSign θ a s.2 : ℂ) * w k q.1 s) *
          ℓ 1 (bulkFamilyDeriv θ a (x q.2.1)) * 𝒳 q.2.2).coeff s := by
  rfl

/-- The new value as a series: the loop variable times the derivative of `w`, plus the product
part. -/
def bulkValueSeries (k : ℕ) (o : I) : TwistSeries (bulkTwist θ A hA (Finsupp.single a 1)) :=
  (if k = 0 then 0 else ℓ 1 (bulkFamilyDeriv θ a (w (k - 1) o))) +
    bulkProductSeries θ A hA a e χ x w Q k o

theorem bulkValueSeries_def (k : ℕ) (o : I) : bulkValueSeries θ A hA a e χ x w Q k o =
    (if k = 0 then 0 else ℓ 1 (bulkFamilyDeriv θ a (w (k - 1) o))) +
      bulkProductSeries θ A hA a e χ x w Q k o := by
  rfl

theorem bulkProductSeries_grade (k : ℕ) (o : I) :
    BulkGrade 1 (bulkProductSeries θ A hA a e χ x w Q k o) := by
  rw [bulkGrade_iff]
  intro s hs
  rw [bulkProductSeries_coeff] at hs
  obtain ⟨q, hq⟩ := TauCeti.exists_ne_zero_of_finsum_ne_zero hs
  exact (bulkGrade_iff _ _).mp (((BulkGrade.lift θ A hA _ 0 _).mul θ A hA
    (BulkGrade.lift θ A hA _ 1 _)).mul θ A hA (BulkGrade.classMonomial θ A hA _ e χ x q.2.2)) s
    (right_ne_zero_of_mul hq)

theorem bulkValueSeries_grade (k : ℕ) (o : I) :
    BulkGrade 1 (bulkValueSeries θ A hA a e χ x w Q k o) := by
  rw [bulkGrade_iff]
  intro s hs
  rw [bulkValueSeries_def, TwistSeries.coeff_add] at hs
  by_cases h : (bulkProductSeries θ A hA a e χ x w Q k o).coeff s = 0
  · rw [h, add_zero] at hs
    by_cases hk : k = 0
    · rw [if_pos hk] at hs
      exact absurd (TwistSeries.coeff_zero s) hs
    · rw [if_neg hk] at hs
      exact (bulkGrade_iff _ _).mp (BulkGrade.lift θ A hA _ 1 _) s hs
  · exact (bulkGrade_iff _ _).mp (bulkProductSeries_grade θ A hA a e χ x w Q k o) s h

/-- The new value as a family. -/
def bulkValueFamily (k : ℕ) (o : I) (s : L × (J →₀ ℕ)) : ℂ :=
  (bulkValueSeries θ A hA a e χ x w Q k o).coeff ((s.1, 1), s.2)

theorem bulkValueFamily_def (k : ℕ) (o : I) (s : L × (J →₀ ℕ)) :
    bulkValueFamily θ A hA a e χ x w Q k o s =
      (bulkValueSeries θ A hA a e χ x w Q k o).coeff ((s.1, 1), s.2) := by
  rfl

theorem bulkLift_valueFamily (k : ℕ) (o : I) :
    ℓ 1 (bulkValueFamily θ A hA a e χ x w Q k o) = bulkValueSeries θ A hA a e χ x w Q k o :=
  bulkLift_coeff_grade θ A hA _ 1 _ (bulkValueSeries_grade θ A hA a e χ x w Q k o)

theorem bulkValueFamily_support (k : ℕ) (o : I) (s : L × (J →₀ ℕ))
    (hs : (s.1, s.2 + 1 • Finsupp.single a 1) ∉ A) :
    bulkValueFamily θ A hA a e χ x w Q k o s = 0 :=
  TwistSeries.coeff_eq_zero _ _ fun h => hs ((bulkTwist_mem_K θ A hA _ _).mp h.1)

theorem bulkValueFamily_odd (k : ℕ) (o : I) (s : L × (J →₀ ℕ))
    (hs : ∃ j, Odd (θ j) ∧ 1 < s.2 j) : bulkValueFamily θ A hA a e χ x w Q k o s = 0 := by
  refine TwistSeries.coeff_eq_zero _ _ fun h => ?_
  obtain ⟨j, hj, hlt⟩ := hs
  exact absurd ((bulkTwist_good θ A hA _ _).mp h.2 j hj) (not_le.mpr hlt)

end

end HodgeAtoms
