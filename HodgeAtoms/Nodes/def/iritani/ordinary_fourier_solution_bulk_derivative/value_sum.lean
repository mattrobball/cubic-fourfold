module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

/-- A sum over a curve class, a loop degree, a label and a monomial, with bounded loop degrees and
finitely many pairs of a class and a monomial, as an iterated sum. -/
theorem finsum_bulk_index {D I Q V : Type*} [Fintype I] [AddCommMonoid V] (g : D × ℕ × I × Q → V)
    (N : ℕ) (T : Finset (D × Q)) (h : ∀ d k t P, g (d, k, t, P) ≠ 0 → k < N ∧ (d, P) ∈ T) :
    ∑ᶠ q, g q = ∑ k ∈ Finset.range N, ∑ t, ∑ᶠ p : D × Q, g (p.1, k, t, p.2) := by
  let ψ : (ℕ × I) × (D × Q) → D × ℕ × I × Q := fun r => (r.2.1, r.1.1, r.1.2, r.2.2)
  have hψ : Function.Injective ψ := by
    rintro ⟨⟨k, t⟩, ⟨d, P⟩⟩ ⟨⟨k', t'⟩, ⟨d', P'⟩⟩ h
    have h1 : d = d' := congrArg (fun q => q.1) h
    have h2 : k = k' := congrArg (fun q => q.2.1) h
    have h3 : t = t' := congrArg (fun q => q.2.2.1) h
    have h4 : P = P' := congrArg (fun q => q.2.2.2) h
    rw [h1, h2, h3, h4]
  have hinner : ∀ k t, ∑ᶠ p : D × Q, g (p.1, k, t, p.2) = ∑ p ∈ T, g (p.1, k, t, p.2) :=
    fun k t => finsum_eq_sum_of_support_subset _ fun p hp => Finset.mem_coe.mpr (h _ _ _ _ hp).2
  rw [finsum_eq_finsum_comp_of_support ψ hψ g fun q _ => ⟨((q.2.1, q.2.2.1), (q.1, q.2.2.2)), rfl⟩,
    finsum_eq_sum_of_support_subset (s := (Finset.range N ×ˢ Finset.univ) ×ˢ T),
    Finset.sum_product, Finset.sum_product]
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => (hinner k t).symm
  · rintro ⟨⟨k, t⟩, ⟨d, P⟩⟩ hq
    obtain ⟨h1, h2⟩ := h d k t P hq
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr h1, Finset.mem_univ _⟩, h2⟩)

/-- If the coefficients of a sequence of series vanish eventually, so do those of all products. -/
theorem TwistSeries.eventually_mul {G I : Type*} [AddCommMonoid G] {T : TwistData G}
    (F : ℕ → I → TwistSeries T) (h : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, (F k t).coeff s = 0) (s : G) :
    ∃ M, ∀ k, M ≤ k → ∀ t (f : TwistSeries T), (F k t * f).coeff s = 0 := by
  choose M hM using h
  refine ⟨(T.anti s).sup fun p => M p.1, fun k hk t f => ?_⟩
  by_contra hne
  obtain ⟨p, hp, h1, -⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ s hne
  exact h1 (hM p.1 k ((Finset.le_sup (f := fun p => M p.1) hp).trans hk) t)

section

variable {L J I D V : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I] [Fintype I]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [AddCommGroup V] [Module ℂ V]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (a : J) (e : D → L) (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ)
    (w : ℕ → I → L × (J →₀ ℕ) → ℂ) (Q : I → I → D × (I →₀ ℕ) → I → ℂ)

local notation "ℓ" => bulkLift θ A hA (Finsupp.single a 1)
local notation "𝒳" => bulkClassMonomial θ A hA (Finsupp.single a 1) e χ x
local notation "dw" => fun (k : ℕ) (t : I) => ℓ 1 (bulkFamilyDeriv θ a (w k t))
local notation "uw" => fun (k : ℕ) (t : I) =>
  ℓ 0 (fun s => (bulkDerivSign θ a s.2 : ℂ) * w k t s)
local notation "dx" => fun (j : I) => ℓ 1 (bulkFamilyDeriv θ a (x j))

/-- The coefficients of the product part multiplied with a monomial. -/
theorem bulkProductSeries_mul_coeff (hfib : ∀ l : L, {d | e d = l}.Finite) (hx0 : ∀ i, x i 0 = 0)
    (k : ℕ) (o : I) (p : D × (I →₀ ℕ)) (s : (L × ℕ) × (J →₀ ℕ)) :
    (bulkProductSeries θ A hA a e χ x w Q k o * 𝒳 p).coeff s =
      ∑ᶠ q : I × I × (D × (I →₀ ℕ)), Q q.2.1 q.1 q.2.2 o *
        (uw k q.1 * dx q.2.1 * 𝒳 q.2.2 * 𝒳 p).coeff s := by
  refine TwistSeries.coeff_mul_of_finsum _ _ (fun q : I × I × (D × (I →₀ ℕ)) => Q q.2.1 q.1 q.2.2 o)
    (fun q => uw k q.1 * dx q.2.1 * 𝒳 q.2.2) (fun s => ?_)
    (fun s => bulkProductSeries_coeff θ A hA a e χ x w Q k o s) s
  obtain ⟨Φ, hΦ⟩ := bulkClassMonomial_mul_finite θ A hA (Finsupp.single a 1) e χ hfib x hx0 s
  refine (Finset.finite_toSet (Finset.univ ×ˢ (Finset.univ ×ˢ Φ))).subset ?_
  rintro ⟨t, j, p⟩ hq
  refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
  by_contra hp
  exact hq (hΦ p hp _)

/-- For every element the new value vanishes there in all large loop degrees. -/
theorem bulkValueFamily_eventually (hw : ∀ k t s, s ∉ A → w k t s = 0)
    (hwfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0) (s : L × (J →₀ ℕ)) :
    ∃ M, ∀ k, M ≤ k → ∀ o, bulkValueFamily θ A hA a e χ x w Q k o s = 0 := by
  have h1 : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, (uw k t).coeff s = 0 := by
    intro s
    obtain ⟨M, hM⟩ := hwfin (s.1.1, s.2)
    refine ⟨M, fun k hk t => ?_⟩
    rw [bulkLift_coeff, hM k hk t, mul_zero, ite_self]
  obtain ⟨M₁, hM₁⟩ := TwistSeries.eventually_mul (fun k t => uw k t) h1 ((s.1, 1), s.2)
  obtain ⟨M₂, hM₂⟩ := hwfin (s.1, s.2 + Finsupp.single a 1)
  refine ⟨max M₁ M₂ + 1, fun k hk o => ?_⟩
  have hk1 : M₁ ≤ k := (le_max_left _ _).trans ((Nat.le_succ _).trans hk)
  have hk2 : M₂ ≤ k - 1 := (le_max_right _ _).trans (Nat.le_sub_one_of_lt hk)
  rw [bulkValueFamily_def, bulkValueSeries_def, TwistSeries.coeff_add,
    if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hk)), bulkLift_coeff,
    bulkFamilyDeriv_def, hM₂ _ hk2, mul_zero, ite_self, zero_add, bulkProductSeries_coeff]
  refine (finsum_congr fun q => ?_).trans finsum_zero
  rw [mul_assoc (ℓ 0 _), hM₁ k hk1, mul_zero]

/-- The differential equation for sums of signed products. If the values `S` satisfy the
differential equation with structure constants `Q`, then the left derivative of the sum of the
products of `w` and the monomials in `x` with the values `S`, with the loop degree lowered by one,
is the same sum for the new value `bulkValueFamily`. -/
theorem bulkValue_sum (ϑ : I → ℤ) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (he : ∀ d, (e d, 0) ∈ A) (hadd : ∀ d d', e (d + d') = e d + e d')
    (hχ : ∀ d d', χ (d + d') = χ d * χ d') (hfib : ∀ l : L, {d | e d = l}.Finite)
    (hx : ∀ i s, s ∉ A → x i s = 0) (hx0 : ∀ i, x i 0 = 0)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (hw : ∀ k t s, s ∉ A → w k t s = 0)
    (hwfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0)
    (hS0 : ∀ t d (P : I →₀ ℕ) j, S t (d, P + Finsupp.single j 1) 0 = 0)
    (hQDE : ∀ i t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      (fourierLeftBulkCoefficient ϑ i P : ℂ) • S t (d, P + Finsupp.single i 1) (n + 1) =
        ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
          ((-1 : ℂ) ^ bulkCrossExp ϑ PP.1 PP.2) •
            ∑ o, Q i t (dd.1, PP.1) o • S o (dd.2, PP.2) n)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    ∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z - 1 ≤ (q.2.1 : ℤ) then
        (χ q.1 * ((fourierLeftBulkCoefficient θ a m : ℂ) *
          bulkFamilyProdList θ (w q.2.1 q.2.2.1 :: (q.2.2.2.toMultiset.sort (· ≤ ·)).map x)
            (l - e q.1, m + Finsupp.single a 1))) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - (z - 1)).toNat else 0) =
      ∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ (bulkValueFamily θ A hA a e χ x w Q q.2.1 q.2.2.1 ::
            (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) := by
  let s₀ : (L × ℕ) × (J →₀ ℕ) := ((l, 1), m)
  have hcomm := bulkLift_letters_comm θ A hA (Finsupp.single a 1) ϑ x hpar
  have hXmul : ∀ p q, 𝒳 p * 𝒳 q = ((-1 : ℂ) ^ bulkCrossExp ϑ p.2 q.2) • 𝒳 (p + q) := fun p q =>
    bulkClassMonomial_mul θ A hA _ e χ ϑ he hadd hχ x hcomm p q
  have hXsq : ∀ p : D × (I →₀ ℕ), (∃ i, Odd (ϑ i) ∧ 1 < p.2 i) → 𝒳 p = 0 := by
    rintro p ⟨i, hi, hlt⟩
    rw [bulkClassMonomial_def, superMonomial_eq_zero ϑ _ hcomm p.2 i hi hlt, mul_zero]
  obtain ⟨Φ, hΦ⟩ := bulkClassMonomial_mul_finite θ A hA (Finsupp.single a 1) e χ hfib x hx0 s₀
  obtain ⟨M₁, hM₁⟩ := TwistSeries.eventually_mul (fun k t => uw k t) (fun s => by
    obtain ⟨M, hM⟩ := hwfin (s.1.1, s.2)
    refine ⟨M, fun k hk t => ?_⟩
    dsimp only
    rw [bulkLift_coeff, hM k hk t, mul_zero, ite_self]) s₀
  obtain ⟨M₂, hM₂⟩ := TwistSeries.eventually_mul (fun k t => dw k t) (fun s => by
    obtain ⟨M, hM⟩ := hwfin (s.1.1, s.2 + Finsupp.single a 1)
    refine ⟨M, fun k hk t => ?_⟩
    dsimp only
    rw [bulkLift_coeff, bulkFamilyDeriv_def, hM k hk t, mul_zero, ite_self]) s₀
  obtain ⟨N, hN₁, hN₂⟩ : ∃ N, M₁ ≤ N ∧ M₂ ≤ N := ⟨max M₁ M₂, le_max_left _ _, le_max_right _ _⟩
  -- the terms
  let E : ℤ → ℕ → ℂ → I → D × (I →₀ ℕ) → V := fun z k c t p =>
    if z ≤ (k : ℤ) then c • S t p ((k : ℤ) - z).toNat else 0
  have hE0 : ∀ z k t p, E z k 0 t p = 0 := fun z k t p => by
    show (if z ≤ (k : ℤ) then (0 : ℂ) • S t p ((k : ℤ) - z).toNat else 0) = 0
    rw [zero_smul, ite_self]
  have hEadd : ∀ z k c c' t p, E z k (c + c') t p = E z k c t p + E z k c' t p := by
    intro z k c c' t p
    by_cases h : z ≤ (k : ℤ)
    · exact (if_pos h).trans ((add_smul _ _ _).trans
        (congrArg₂ (· + ·) (if_pos h).symm (if_pos h).symm))
    · exact (if_neg h).trans ((add_zero (0 : V)).symm.trans
        (congrArg₂ (· + ·) (if_neg h).symm (if_neg h).symm))
  have hEsucc : ∀ k c t p, E z (k + 1) c t p = E (z - 1) k c t p := by
    intro k c t p
    have h1 : (((k + 1 : ℕ) : ℤ) - z).toNat = ((k : ℤ) - (z - 1)).toNat := by
      congr 1
      push_cast
      ring
    by_cases h : z - 1 ≤ (k : ℤ)
    · have h' : z ≤ ((k + 1 : ℕ) : ℤ) := by
        push_cast
        exact sub_le_iff_le_add.mp h
      refine (if_pos h').trans (Eq.trans ?_ (if_pos h).symm)
      rw [h1]
    · have h' : ¬ z ≤ ((k + 1 : ℕ) : ℤ) := fun h' => h (by
        push_cast at h'
        exact sub_le_iff_le_add.mpr h')
      exact (if_neg h').trans (if_neg h).symm
  let c₁ : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k t p => (dw k t * 𝒳 p).coeff s₀
  let c₂ : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k t p =>
    if ∀ i, Odd (ϑ i) → p.2 i ≤ 1 then ∑ j, superDerivCoeff ϑ p.2 j *
      (uw k t * dx j * 𝒳 (p.1, p.2 - Finsupp.single j 1)).coeff s₀ else 0
  let c₃ : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k o p =>
    (bulkProductSeries θ A hA a e χ x w Q k o * 𝒳 p).coeff s₀
  let T : Finset (D × (I →₀ ℕ)) := Φ ∪ Φ.biUnion fun p =>
    Finset.univ.image fun j => (p.1, p.2 + Finsupp.single j 1)
  have hc₁ : ∀ k t p, c₁ k t p ≠ 0 → k < N ∧ p ∈ Φ := by
    intro k t p h
    refine ⟨not_le.mp fun hk => h (hM₂ k (hN₂.trans hk) t _), ?_⟩
    by_contra hp
    exact h (hΦ p hp _)
  have hc₂ : ∀ k t p, c₂ k t p ≠ 0 → k < N ∧ p ∈ T := by
    intro k t p h
    have hsq : ∀ i, Odd (ϑ i) → p.2 i ≤ 1 := by
      by_contra hsq
      exact h (if_neg hsq)
    have h1 : (∑ j, superDerivCoeff ϑ p.2 j *
        (uw k t * dx j * 𝒳 (p.1, p.2 - Finsupp.single j 1)).coeff s₀) ≠ 0 := fun h1 =>
      h ((if_pos hsq).trans h1)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hj1 : p.2 j ≠ 0 := fun h0 => hj (by rw [superDerivCoeff_eq_zero ϑ p.2 j h0, zero_mul])
    have hj2 := right_ne_zero_of_mul hj
    refine ⟨not_le.mp fun hk => hj2 ?_, ?_⟩
    · rw [mul_assoc (uw k t)]
      exact hM₁ k (hN₁.trans hk) t _
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(p.1, p.2 - Finsupp.single j 1), ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩)
      · by_contra hp
        exact hj2 (hΦ _ hp _)
      · refine Prod.ext rfl ?_
        exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj1))
  have hc₃0 : ∀ k, N ≤ k → ∀ o p, c₃ k o p = 0 := by
    intro k hk o p
    refine (bulkProductSeries_mul_coeff θ A hA a e χ x w Q hfib hx0 k o p s₀).trans
      ((finsum_congr fun q => ?_).trans finsum_zero)
    rw [mul_assoc, mul_assoc, hM₁ k (hN₁.trans hk) q.1, mul_zero]
  have hc₃ : ∀ k o p, c₃ k o p ≠ 0 → k < N ∧ p ∈ Φ := by
    intro k o p h
    refine ⟨not_le.mp fun hk => h (hc₃0 k hk o p), ?_⟩
    by_contra hp
    exact h (hΦ p hp _)
  have hEfin : ∀ (z : ℤ) (k : ℕ) (t : I) (c : D × (I →₀ ℕ) → ℂ) (T : Finset (D × (I →₀ ℕ))),
      (∀ p, c p ≠ 0 → p ∈ T) → (Function.support fun p => E z k (c p) t p).Finite := by
    intro z k t c T hT
    refine T.finite_toSet.subset fun p hp => Finset.mem_coe.mpr (hT p fun h0 => hp ?_)
    show E z k (c p) t p = 0
    rw [h0, hE0]
  -- the left side
  have hL : ∀ q : D × ℕ × I × (I →₀ ℕ), (if z - 1 ≤ (q.2.1 : ℤ) then
      (χ q.1 * ((fourierLeftBulkCoefficient θ a m : ℂ) *
        bulkFamilyProdList θ (w q.2.1 q.2.2.1 :: (q.2.2.2.toMultiset.sort (· ≤ ·)).map x)
          (l - e q.1, m + Finsupp.single a 1))) •
        S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - (z - 1)).toNat else 0) =
      E (z - 1) q.2.1 (c₁ q.2.1 q.2.2.1 (q.1, q.2.2.2) + c₂ q.2.1 q.2.2.1 (q.1, q.2.2.2))
        q.2.2.1 (q.1, q.2.2.2) := by
    intro q
    rw [bulkDeriv_coeff θ A hA a e χ x ϑ he hx hpar (w q.2.1 q.2.2.1) (hw _ _) q.1 q.2.2.2 l m hm]
  -- the right side
  have hR : ∀ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
      (χ q.1 * bulkFamilyProdList θ (bulkValueFamily θ A hA a e χ x w Q q.2.1 q.2.2.1 ::
          (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
        S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) =
      E z q.2.1 ((if q.2.1 = 0 then 0 else c₁ (q.2.1 - 1) q.2.2.1 (q.1, q.2.2.2)) +
        c₃ q.2.1 q.2.2.1 (q.1, q.2.2.2)) q.2.2.1 (q.1, q.2.2.2) := by
    intro q
    have h1 : (bulkValueSeries θ A hA a e χ x w Q q.2.1 q.2.2.1 * 𝒳 (q.1, q.2.2.2)).coeff s₀ =
        (if q.2.1 = 0 then 0 else c₁ (q.2.1 - 1) q.2.2.1 (q.1, q.2.2.2)) +
          c₃ q.2.1 q.2.2.1 (q.1, q.2.2.2) := by
      rw [bulkValueSeries_def, add_mul, TwistSeries.coeff_add]
      refine congrArg (· + c₃ q.2.1 q.2.2.1 (q.1, q.2.2.2)) ?_
      by_cases h0 : q.2.1 = 0
      · rw [if_pos h0, if_pos h0, zero_mul, TwistSeries.coeff_zero]
      · rw [if_neg h0, if_neg h0]
    rw [bulkGrouped_coeff θ A hA a e χ x he hx _
      (fun s hs => bulkValueFamily_support θ A hA a e χ x w Q q.2.1 q.2.2.1 s hs) q.1 q.2.2.2 l m hm,
      bulkLift_valueFamily, h1]
  have hLsum : ∑ᶠ q : D × ℕ × I × (I →₀ ℕ),
      E (z - 1) q.2.1 (c₁ q.2.1 q.2.2.1 (q.1, q.2.2.2) + c₂ q.2.1 q.2.2.1 (q.1, q.2.2.2))
        q.2.2.1 (q.1, q.2.2.2) =
      ∑ k ∈ Finset.range N, ((∑ t, ∑ᶠ p, E (z - 1) k (c₁ k t p) t p) +
        ∑ t, ∑ᶠ p, E (z - 1) k (c₂ k t p) t p) := by
    rw [finsum_bulk_index _ N T]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← finsum_add_distrib (hEfin _ _ _ _ Φ fun p hp => (hc₁ k t p hp).2)
        (hEfin _ _ _ _ T fun p hp => (hc₂ k t p hp).2)]
      exact finsum_congr fun p => hEadd _ _ _ _ _ _
    · intro d k t P h
      by_cases h1 : c₁ k t (d, P) = 0
      · by_cases h2 : c₂ k t (d, P) = 0
        · refine absurd ?_ h
          show E (z - 1) k (c₁ k t (d, P) + c₂ k t (d, P)) t (d, P) = 0
          rw [h1, h2, add_zero, hE0]
        · exact hc₂ k t _ h2
      · exact ⟨(hc₁ k t _ h1).1, Finset.mem_union_left _ (hc₁ k t _ h1).2⟩
  have hRsum : ∑ᶠ q : D × ℕ × I × (I →₀ ℕ),
      E z q.2.1 ((if q.2.1 = 0 then 0 else c₁ (q.2.1 - 1) q.2.2.1 (q.1, q.2.2.2)) +
        c₃ q.2.1 q.2.2.1 (q.1, q.2.2.2)) q.2.2.1 (q.1, q.2.2.2) =
      ∑ k ∈ Finset.range (N + 1),
        ((∑ t, ∑ᶠ p, E z k (if k = 0 then 0 else c₁ (k - 1) t p) t p) +
          ∑ t, ∑ᶠ p, E z k (c₃ k t p) t p) := by
    have hc₁' : ∀ k t p, (if k = 0 then 0 else c₁ (k - 1) t p) ≠ 0 → k < N + 1 ∧ p ∈ Φ := by
      intro k t p h
      have hk : k ≠ 0 := fun hk => h (if_pos hk)
      rw [if_neg hk] at h
      obtain ⟨h1, h2⟩ := hc₁ _ t p h
      exact ⟨by omega, h2⟩
    rw [finsum_bulk_index _ (N + 1) Φ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← finsum_add_distrib (hEfin _ _ _ _ Φ fun p hp => (hc₁' k t p hp).2)
        (hEfin _ _ _ _ Φ fun p hp => (hc₃ k t p hp).2)]
      exact finsum_congr fun p => hEadd _ _ _ _ _ _
    · intro d k t P h
      by_cases h1 : (if k = 0 then 0 else c₁ (k - 1) t (d, P)) = 0
      · by_cases h2 : c₃ k t (d, P) = 0
        · refine absurd ?_ h
          show E z k ((if k = 0 then 0 else c₁ (k - 1) t (d, P)) + c₃ k t (d, P)) t (d, P) = 0
          rw [h1, h2, add_zero, hE0]
        · exact ⟨(hc₃ k t _ h2).1.trans (Nat.lt_succ_self N), (hc₃ k t _ h2).2⟩
      · exact hc₁' k t _ h1
  -- the letters
  have hstar : ∀ k, ∑ t, ∑ᶠ p, E (z - 1) k (c₂ k t p) t p = ∑ o, ∑ᶠ p, E z k (c₃ k o p) o p := by
    intro k
    by_cases hz : z ≤ (k : ℤ)
    · have hn : ((k : ℤ) - (z - 1)).toNat = ((k : ℤ) - z).toNat + 1 := by omega
      have h1 : ∀ t p, E (z - 1) k (c₂ k t p) t p = c₂ k t p • S t p (((k : ℤ) - z).toNat + 1) := by
        intro t p
        refine (if_pos ((sub_one_lt z).le.trans hz)).trans ?_
        rw [hn]
      have h2 : ∀ o p, E z k (c₃ k o p) o p = c₃ k o p • S o p ((k : ℤ) - z).toNat :=
        fun o p => if_pos hz
      rw [Finset.sum_congr rfl fun t _ => finsum_congr (h1 t),
        Finset.sum_congr rfl fun o _ => finsum_congr (h2 o)]
      exact bulkStarSum s₀ ϑ (uw k) dx 𝒳 Q S (bulkProductSeries θ A hA a e χ x w Q k) hXmul hXsq Φ hΦ
        (fun o p => bulkProductSeries_mul_coeff θ A hA a e χ x w Q hfib hx0 k o p s₀) hQDE _
    · have h2 : ∀ o p, E z k (c₃ k o p) o p = 0 := fun o p => if_neg hz
      rw [Finset.sum_eq_zero fun o _ => (finsum_congr (h2 o)).trans finsum_zero]
      refine Finset.sum_eq_zero fun t _ => (finsum_congr fun p => ?_).trans finsum_zero
      by_cases hz' : z - 1 ≤ (k : ℤ)
      swap
      · exact if_neg hz'
      by_cases hc : c₂ k t p = 0
      · rw [hc, hE0]
      have hsq : ∀ i, Odd (ϑ i) → p.2 i ≤ 1 := by
        by_contra hsq
        exact hc (if_neg hsq)
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun h1 => hc ((if_pos hsq).trans h1)
      have hj1 : p.2 j ≠ 0 := fun h0 => hj (by rw [superDerivCoeff_eq_zero ϑ p.2 j h0, zero_mul])
      have hp : p = (p.1, p.2 - Finsupp.single j 1 + Finsupp.single j 1) :=
        Prod.ext rfl (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj1))).symm
      have hn : ((k : ℤ) - (z - 1)).toNat = 0 := by omega
      refine (if_pos hz').trans ?_
      rw [hn, hp, hS0, smul_zero]
  rw [finsum_congr hL, finsum_congr hR, hLsum, hRsum, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun t _ =>
      (finsum_congr fun p => (congrArg (fun c => E z 0 c t p) (if_pos rfl)).trans
        (hE0 z 0 t p)).trans finsum_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => finsum_congr fun p => ?_
    rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, hEsucc]
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero fun t _ =>
      (finsum_congr fun p => (congrArg (fun c => E z N c t p) (hc₃0 N le_rfl t p)).trans
        (hE0 z N t p)).trans finsum_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ => hstar k

end

end HodgeAtoms
