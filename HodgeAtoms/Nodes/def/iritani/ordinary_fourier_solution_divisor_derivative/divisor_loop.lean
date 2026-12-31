module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.weight_derivation
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

/-- The divisor equation under a sum over curve classes and monomials: the weights of the curve
classes are traded for one more letter in the direction `ξ` and one loop mode. -/
theorem divisorLetter_sum {I D V M : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid D]
    [AddCommGroup V] [Module ℂ V] [AddCommMonoid M] {T : TwistData M} (s₀ : M) (ϑ : I → ℤ)
    (u : I → TwistSeries T) (X : D × (I →₀ ℕ) → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (hXsq : ∀ p, (∃ i, Odd (ϑ i) ∧ 1 < p.2 i) → X p = 0)
    (Φ : Finset (D × (I →₀ ℕ))) (hΦ : ∀ p ∉ Φ, ∀ f, (f * X p).coeff s₀ = 0)
    (ε : D → ℂ) (ξ : I → ℂ) (μ : V →ₗ[ℂ] V)
    (hDiv : ∀ t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      ∑ i, (ξ i * (fourierLeftBulkCoefficient ϑ i P : ℂ)) • S t (d, P + Finsupp.single i 1) (n + 1) =
        ε d • S t (d, P) (n + 1) + μ (S t (d, P) n))
    (n : ℕ) (t : I) :
    (∑ᶠ p : D × (I →₀ ℕ), (ε p.1 * (u t * X p).coeff s₀) • S t p (n + 1)) +
        μ (∑ᶠ p : D × (I →₀ ℕ), (u t * X p).coeff s₀ • S t p n) =
      ∑ᶠ p : D × (I →₀ ℕ), (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then ∑ j, superDerivCoeff ϑ p.2 j *
        (ξ j * (u t * X (p.1, p.2 - Finsupp.single j 1)).coeff s₀) else 0) • S t p (n + 1) := by
  let a : D × (I →₀ ℕ) → ℂ := fun p => (u t * X p).coeff s₀
  have ha : ∀ p, a p ≠ 0 → p ∈ Φ := fun p h => by_contra fun hp => h (hΦ p hp _)
  let g : I → D × (I →₀ ℕ) → V := fun j p =>
    (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then superDerivCoeff ϑ p.2 j *
      (ξ j * a (p.1, p.2 - Finsupp.single j 1)) else 0) • S t p (n + 1)
  let φ : I → D × (I →₀ ℕ) → D × (I →₀ ℕ) := fun j p => (p.1, p.2 + Finsupp.single j 1)
  have hφ : ∀ j, Function.Injective (φ j) := by
    rintro j ⟨d, P⟩ ⟨d', P'⟩ he
    have h1 : d = d' := congrArg Prod.fst he
    have h2 : P + Finsupp.single j 1 = P' + Finsupp.single j 1 := congrArg Prod.snd he
    rw [h1, add_right_cancel h2]
  have hg : ∀ j p, g j p ≠ 0 → ∃ p' ∈ Φ, φ j p' = p := by
    rintro j ⟨d, P⟩ hne
    have h1 := left_ne_zero_of_smul hne
    have hsq : ∀ l, Odd (ϑ l) → P l ≤ 1 := by
      by_contra hsq
      exact h1 (if_neg hsq)
    have h2 : superDerivCoeff ϑ P j * (ξ j * a (d, P - Finsupp.single j 1)) ≠ 0 := fun h2 =>
      h1 ((if_pos hsq).trans h2)
    have h3 : P j ≠ 0 := fun h3 =>
      left_ne_zero_of_mul h2 (superDerivCoeff_eq_zero ϑ P j h3)
    exact ⟨(d, P - Finsupp.single j 1), ha _ (right_ne_zero_of_mul (right_ne_zero_of_mul h2)),
      Prod.ext rfl (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h3)))⟩
  have hgfin : ∀ j, (Function.support (g j)).Finite := fun j =>
    (Φ.finite_toSet.image (φ j)).subset fun p hp => by
      obtain ⟨p', h1, h2⟩ := hg j p hp
      exact ⟨p', h1, h2⟩
  have hgφ : ∀ j p, g j (φ j p) = (a p * (ξ j * (fourierLeftBulkCoefficient ϑ j p.2 : ℂ))) •
      S t (p.1, p.2 + Finsupp.single j 1) (n + 1) := by
    rintro j ⟨d, P⟩
    refine congrArg (· • S t (d, P + Finsupp.single j 1) (n + 1)) ?_
    by_cases hsq : ∀ l, Odd (ϑ l) → (P + Finsupp.single j 1 : I →₀ ℕ) l ≤ 1
    · refine (if_pos hsq).trans ?_
      show superDerivCoeff ϑ (P + Finsupp.single j 1) j *
        (ξ j * a (d, P + Finsupp.single j 1 - Finsupp.single j 1)) = _
      rw [superDerivCoeff_add_single ϑ P j hsq, add_tsub_cancel_right]
      ring
    · refine (if_neg hsq).trans ?_
      push Not at hsq
      show (0 : ℂ) = a (d, P) * (ξ j * (fourierLeftBulkCoefficient ϑ j P : ℂ))
      rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd ϑ j P hsq, Int.cast_zero, mul_zero,
        mul_zero]
  have hafin : ∀ f : D × (I →₀ ℕ) → V, (Function.support fun p => a p • f p).Finite := fun f =>
    Φ.finite_toSet.subset fun p hp => ha p (left_ne_zero_of_smul hp)
  have h1 : (∑ᶠ p : D × (I →₀ ℕ), (ε p.1 * a p) • S t p (n + 1)) + μ (∑ᶠ p, a p • S t p n) =
      ∑ᶠ p : D × (I →₀ ℕ), ∑ j, g j (φ j p) := by
    rw [show μ (∑ᶠ p, a p • S t p n) = ∑ᶠ p, μ (a p • S t p n) from
      μ.toAddMonoidHom.map_finsum (hafin _), ← finsum_add_distrib]
    · refine finsum_congr fun p => ?_
      rw [Finset.sum_congr rfl fun j _ => hgφ j p]
      by_cases hp : a p = 0
      · rw [hp, mul_zero, zero_smul, zero_smul, map_zero, add_zero]
        exact (Finset.sum_eq_zero fun j _ => by rw [zero_mul, zero_smul]).symm
      · have hsq : ∀ l, Odd (ϑ l) → p.2 l ≤ 1 := by
          by_contra hsq
          push Not at hsq
          refine hp ?_
          show (u t * X p).coeff s₀ = 0
          rw [hXsq p hsq, mul_zero, TwistSeries.coeff_zero]
        rw [Finset.sum_congr rfl fun j _ => mul_smul (a p) _ _, ← Finset.smul_sum,
          hDiv t p.1 p.2 n hsq, smul_add, map_smul, mul_comm, mul_smul]
    · exact (hafin fun p => ε p.1 • S t p (n + 1)).subset fun p hp => by
        rw [Function.mem_support, mul_comm, mul_smul] at hp
        exact hp
    · exact Φ.finite_toSet.subset fun p hp => ha p fun h0 => hp (by
        show μ (a p • S t p n) = 0
        rw [h0, zero_smul, map_zero])
  refine h1.trans ?_
  rw [finsum_sum_comm Finset.univ (fun p j => g j (φ j p))
      (fun j _ => (hgfin j).preimage (hφ j).injOn),
    Finset.sum_congr rfl fun j _ => (finsum_eq_finsum_comp_of_support (φ j) (hφ j) (g j)
      fun p hp => (hg j p hp).imp fun _ h => h.2).symm,
    ← finsum_sum_comm Finset.univ (fun p j => g j p) fun j _ => hgfin j]
  refine finsum_congr fun p => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • S t p (n + 1)) ?_
  by_cases hsq : ∀ l, Odd (ϑ l) → p.2 l ≤ 1
  · rw [if_pos hsq]
    exact Finset.sum_congr rfl fun j _ => if_pos hsq
  · rw [if_neg hsq]
    exact Finset.sum_eq_zero fun j _ => if_neg hsq

section

variable {L J I D V : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I] [Fintype I]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [AddCommGroup V] [Module ℂ V]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (e : D → L) (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ) (w : I → L × (J →₀ ℕ) → ℂ)
    (Q : I → I → D × (I →₀ ℕ) → I → ℂ) (η : L →+ ℂ) (ξ : I → ℂ)

local notation "𝓛" => bulkLift θ A hA 0 0
local notation "𝒳" => bulkClassMonomial θ A hA 0 e χ x

/-- One loop degree of the divisor derivative of a solution value: the weight of the Novikov
exponent, plus multiplication by the divisor class one loop mode lower, is the value of the weighted
section plus the value, one loop mode lower, of the star product with the letter family
`η τ + ξ`. -/
theorem divisorLoop_succ (ϑ : I → ℤ) (S : I → D × (I →₀ ℕ) → ℕ → V) (μ : V →ₗ[ℂ] V)
    (W : I → L × (J →₀ ℕ) → ℂ)
    (he : ∀ d, (e d, 0) ∈ A) (hadd : ∀ d d', e (d + d') = e d + e d')
    (hχ : ∀ d d', χ (d + d') = χ d * χ d') (hfib : ∀ l : L, {d | e d = l}.Finite)
    (hx0 : ∀ i, x i 0 = 0)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (hQDE : ∀ i t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      (fourierLeftBulkCoefficient ϑ i P : ℂ) • S t (d, P + Finsupp.single i 1) (n + 1) =
        ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
          ((-1 : ℂ) ^ bulkCrossExp ϑ PP.1 PP.2) •
            ∑ o, Q i t (dd.1, PP.1) o • S o (dd.2, PP.2) n)
    (hDiv : ∀ t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      ∑ i, (ξ i * (fourierLeftBulkCoefficient ϑ i P : ℂ)) • S t (d, P + Finsupp.single i 1) (n + 1) =
        η (e d) • S t (d, P) (n + 1) + μ (S t (d, P) n))
    (hW : ∀ o l m, (l, m) ∈ A → (∀ j, Odd (θ j) → m j ≤ 1) → W o (l, m) =
      ∑ᶠ q : I × I × (D × (I →₀ ℕ)), Q q.2.1 q.1 q.2.2 o * (𝓛 (w q.1) *
        𝓛 (fun s => η s.1 * x q.2.1 s + if s = 0 then ξ q.2.1 else 0) * 𝒳 q.2.2).coeff ((l, 0), m))
    (l : L) (m : J →₀ ℕ) (n : ℕ) :
    η l • (∑ t, ∑ᶠ p, (𝓛 (w t) * 𝒳 p).coeff ((l, 0), m) • S t p (n + 1)) +
        μ (∑ t, ∑ᶠ p, (𝓛 (w t) * 𝒳 p).coeff ((l, 0), m) • S t p n) =
      (∑ t, ∑ᶠ p, (𝓛 (fun s => η s.1 * w t s) * 𝒳 p).coeff ((l, 0), m) • S t p (n + 1)) +
        ∑ o, ∑ᶠ p, (𝓛 (W o) * 𝒳 p).coeff ((l, 0), m) • S o p n := by
  let s₀ : (L × ℕ) × (J →₀ ℕ) := ((l, 0), m)
  have hcomm := bulkLift_letters_comm θ A hA 0 ϑ x hpar
  have hXmul : ∀ p q, 𝒳 p * 𝒳 q = ((-1 : ℂ) ^ bulkCrossExp ϑ p.2 q.2) • 𝒳 (p + q) := fun p q =>
    bulkClassMonomial_mul θ A hA 0 e χ ϑ he hadd hχ x hcomm p q
  have hXsq : ∀ p : D × (I →₀ ℕ), (∃ i, Odd (ϑ i) ∧ 1 < p.2 i) → 𝒳 p = 0 := by
    rintro p ⟨i, hi, hlt⟩
    rw [bulkClassMonomial_def, superMonomial_eq_zero ϑ _ hcomm p.2 i hi hlt, mul_zero]
  obtain ⟨Φ, hΦ⟩ := bulkClassMonomial_mul_finite θ A hA 0 e χ hfib x hx0 s₀
  let y : I → TwistSeries (bulkTwist θ A hA 0) := fun j =>
    𝓛 (fun s => η s.1 * x j s + if s = 0 then ξ j else 0)
  have hy : ∀ j, y j = 𝓛 (fun s => η s.1 * x j s) + ξ j • 1 := by
    intro j
    rw [← bulkLift_one θ A hA 0, ← bulkLift_smul, ← bulkLift_add]
    refine congrArg (𝓛) (funext fun s => ?_)
    rw [mul_ite, mul_one, mul_zero]
  -- the series of the star product
  have hWs : ∀ o p, (𝓛 (W o) * 𝒳 p).coeff s₀ = ∑ᶠ q : I × I × (D × (I →₀ ℕ)),
      Q q.2.1 q.1 q.2.2 o * (𝓛 (w q.1) * y q.2.1 * 𝒳 q.2.2 * 𝒳 p).coeff s₀ := by
    intro o p
    refine TwistSeries.coeff_mul_of_finsum _ _ (fun q : I × I × (D × (I →₀ ℕ)) =>
      Q q.2.1 q.1 q.2.2 o) (fun q => 𝓛 (w q.1) * y q.2.1 * 𝒳 q.2.2) (fun s => ?_) (fun s => ?_) s₀
    · obtain ⟨Φ', hΦ'⟩ := bulkClassMonomial_mul_finite θ A hA 0 e χ hfib x hx0 s
      refine (Finset.finite_toSet (Finset.univ ×ˢ (Finset.univ ×ˢ Φ'))).subset ?_
      rintro ⟨t, j, p⟩ hq
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      by_contra hp
      exact hq (hΦ' p hp _)
    · obtain ⟨⟨l', n'⟩, m'⟩ := s
      rw [bulkLift_coeff]
      by_cases hc : n' = 0 ∧ ((l', n'), m') ∈ (bulkTwist θ A hA 0).K ∧
          (bulkTwist θ A hA 0).good ((l', n'), m')
      · rw [if_pos hc]
        obtain ⟨rfl, hK, hg⟩ := hc
        have hK' : (l', m') ∈ A := by
          have h1 := (bulkTwist_mem_K θ A hA 0 _).mp hK
          rwa [smul_zero, add_zero] at h1
        exact hW o l' m' hK' ((bulkTwist_good θ A hA 0 _).mp hg)
      · rw [if_neg hc]
        refine (finsum_eq_zero_of_forall_eq_zero fun q => mul_eq_zero_of_right _ ?_).symm
        by_contra h0
        refine hc ⟨?_, ?_⟩
        · have hgr := BulkGrade.mul θ A hA (BulkGrade.mul θ A hA (BulkGrade.lift θ A hA 0 0 (w q.1))
            (BulkGrade.lift θ A hA 0 0 (fun s => η s.1 * x q.2.1 s + if s = 0 then ξ q.2.1 else 0)))
              (BulkGrade.classMonomial θ A hA 0 e χ x q.2.2)
          exact (bulkGrade_iff _ _).mp hgr _ h0
        · by_contra h1
          exact h0 (TwistSeries.coeff_eq_zero _ _ h1)
  have hstar := bulkStarSum s₀ ϑ (fun t => 𝓛 (w t)) y 𝒳 Q S (fun o => 𝓛 (W o)) hXmul hXsq Φ hΦ hWs
    hQDE n
  rw [← hstar, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- finitely many classes and monomials
  let T : Finset (D × (I →₀ ℕ)) := Φ ∪ Φ.biUnion fun p =>
    Finset.univ.image fun j => (p.1, p.2 + Finsupp.single j 1)
  let c : (I → TwistSeries (bulkTwist θ A hA 0)) → D × (I →₀ ℕ) → ℂ := fun g p =>
    if ∀ i, Odd (ϑ i) → p.2 i ≤ 1 then ∑ j, superDerivCoeff ϑ p.2 j *
      (𝓛 (w t) * g j * 𝒳 (p.1, p.2 - Finsupp.single j 1)).coeff s₀ else 0
  have hcT : ∀ g p, c g p ≠ 0 → p ∈ T := by
    intro g p h
    have hsq : ∀ i, Odd (ϑ i) → p.2 i ≤ 1 := by
      by_contra hsq
      exact h (if_neg hsq)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun h1 => h ((if_pos hsq).trans h1)
    have hj1 : p.2 j ≠ 0 := fun h0 =>
      left_ne_zero_of_mul hj (superDerivCoeff_eq_zero ϑ p.2 j h0)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(p.1, p.2 - Finsupp.single j 1), ?_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩)
    · by_contra hp
      exact right_ne_zero_of_mul hj (hΦ _ hp _)
    · exact Prod.ext rfl (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj1)))
  have haT : ∀ (f : TwistSeries (bulkTwist θ A hA 0)) p, (f * 𝒳 p).coeff s₀ ≠ 0 → p ∈ T :=
    fun f p h => Finset.mem_union_left _ (by_contra fun hp => h (hΦ p hp _))
  have hfin : ∀ (a : D × (I →₀ ℕ) → ℂ) (n : ℕ), (∀ p, a p ≠ 0 → p ∈ T) →
      (Function.support fun p => a p • S t p n).Finite := fun a n ha =>
    T.finite_toSet.subset fun p hp => ha p (left_ne_zero_of_smul hp)
  have hadd' : ∀ (a b : D × (I →₀ ℕ) → ℂ) (n : ℕ), (∀ p, a p ≠ 0 → p ∈ T) →
      (∀ p, b p ≠ 0 → p ∈ T) → ∑ᶠ p, (a p + b p) • S t p n =
        ∑ᶠ p, a p • S t p n + ∑ᶠ p, b p • S t p n := fun a b n ha hb => by
    rw [← finsum_add_distrib (hfin a n ha) (hfin b n hb)]
    exact finsum_congr fun p => add_smul _ _ _
  have hmulT : ∀ (g : D → ℂ) p, g p.1 * (𝓛 (w t) * 𝒳 p).coeff s₀ ≠ 0 → p ∈ T :=
    fun g p h => haT _ p (right_ne_zero_of_mul h)
  -- the weight derivation
  have hder : η l • (∑ᶠ p, (𝓛 (w t) * 𝒳 p).coeff s₀ • S t p (n + 1)) =
      ∑ᶠ p, (𝓛 (fun s => η s.1 * w t s) * 𝒳 p).coeff s₀ • S t p (n + 1) +
        (∑ᶠ p : D × (I →₀ ℕ), (η (e p.1) * (𝓛 (w t) * 𝒳 p).coeff s₀) • S t p (n + 1) +
          ∑ᶠ p, c (fun j => 𝓛 (fun s => η s.1 * x j s)) p • S t p (n + 1)) := by
    rw [← hadd' _ _ _ (hmulT fun d => η (e d)) (hcT _), ← hadd' _ _ _ (haT _) (fun p hp => ?_),
      smul_finsum]
    · refine finsum_congr fun p => ?_
      rw [smul_smul]
      refine congrArg (· • S t p (n + 1)) ?_
      have h1 := bulkWeightDeriv_grouped_coeff θ A hA 0 η e χ x ϑ hpar (𝓛 (w t)) p.1 p.2 s₀
      rw [bulkWeightDeriv_lift] at h1
      exact h1.trans (add_assoc _ _ _)
    · by_contra hp'
      have h1 := not_not.mp fun h => hp' (hmulT (fun d => η (e d)) p h)
      have h2 := not_not.mp fun h => hp' (hcT (fun j => 𝓛 (fun s => η s.1 * x j s)) p h)
      exact hp (by rw [h1, h2, add_zero])
  have hdiv := divisorLetter_sum s₀ ϑ (fun t => 𝓛 (w t)) 𝒳 S hXsq Φ hΦ (fun d => η (e d)) ξ μ hDiv n t
  have hsplit : ∀ p, c y p = c (fun j => 𝓛 (fun s => η s.1 * x j s)) p + c (fun j => ξ j • 1) p := by
    intro p
    by_cases hsq : ∀ i, Odd (ϑ i) → p.2 i ≤ 1
    · refine (if_pos hsq).trans (Eq.trans ?_ (congrArg₂ (· + ·) (if_pos hsq).symm (if_pos hsq).symm))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy, mul_add, add_mul, TwistSeries.coeff_add, mul_add]
    · refine (if_neg hsq).trans ((add_zero _).symm.trans
        (congrArg₂ (· + ·) (if_neg hsq).symm (if_neg hsq).symm))
  have hcξ : ∀ p, c (fun j => ξ j • 1) p = if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then
      ∑ j, superDerivCoeff ϑ p.2 j *
        (ξ j * (𝓛 (w t) * 𝒳 (p.1, p.2 - Finsupp.single j 1)).coeff s₀) else 0 := by
    intro p
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun j _ => ?_) rfl
    rw [mul_smul_comm, mul_one, smul_mul_assoc, TwistSeries.coeff_smul]
  rw [show (∑ᶠ p : D × (I →₀ ℕ), (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then ∑ j, superDerivCoeff ϑ p.2 j *
      (𝓛 (w t) * y j * 𝒳 (p.1, p.2 - Finsupp.single j 1)).coeff s₀ else 0) • S t p (n + 1)) =
      ∑ᶠ p, c (fun j => 𝓛 (fun s => η s.1 * x j s)) p • S t p (n + 1) +
        ∑ᶠ p, c (fun j => ξ j • 1) p • S t p (n + 1) from
    (finsum_congr fun p => congrArg (· • S t p (n + 1)) (hsplit p)).trans
      (hadd' _ _ _ (hcT _) (hcT _)), hder,
    finsum_congr fun p => congrArg (· • S t p (n + 1)) (hcξ p), ← hdiv]
  abel

/-- The lowest loop mode of the divisor derivative: the weight only acts on the section. -/
theorem divisorLoop_zero (ϑ : I → ℤ) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (he0 : e 0 = 0) (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (hS0 : ∀ t p, p ≠ 0 → S t p 0 = 0) (l : L) (m : J →₀ ℕ) :
    η l • (∑ t, ∑ᶠ p, (𝓛 (w t) * 𝒳 p).coeff ((l, 0), m) • S t p 0) =
      ∑ t, ∑ᶠ p, (𝓛 (fun s => η s.1 * w t s) * 𝒳 p).coeff ((l, 0), m) • S t p 0 := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_finsum]
  refine finsum_congr fun p => ?_
  by_cases hp : p = 0
  swap
  · rw [hS0 t p hp, smul_zero, smul_zero, smul_zero]
  subst hp
  rw [smul_smul]
  refine congrArg (· • S t 0 0) ?_
  have h1 := bulkWeightDeriv_grouped_coeff θ A hA 0 η e χ x ϑ hpar (𝓛 (w t)) 0 0 ((l, 0), m)
  rw [bulkWeightDeriv_lift, he0, map_zero, zero_mul, add_zero] at h1
  refine h1.trans ?_
  have h2 : (if ∀ i, Odd (ϑ i) → (0 : I →₀ ℕ) i ≤ 1 then ∑ j, superDerivCoeff ϑ 0 j *
      (𝓛 (w t) * 𝓛 (fun s => η s.1 * x j s) * 𝒳 ((0 : D), 0 - Finsupp.single j 1)).coeff
        ((l, 0), m) else 0) = 0 := by
    split_ifs with hc
    · exact Finset.sum_eq_zero fun j _ => by rw [superDerivCoeff_eq_zero ϑ 0 j rfl, zero_mul]
    · rfl
  rw [h2, add_zero]
  rfl

end

end HodgeAtoms
