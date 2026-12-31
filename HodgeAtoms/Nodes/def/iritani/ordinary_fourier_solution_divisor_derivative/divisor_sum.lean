module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_loop
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_sum
import Mathlib.Algebra.BigOperators.Intervals

public section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

/-- A sum over classes, loop degrees, labels and monomials of terms that are linear in the coefficient,
as a finite sum over the loop degrees. -/
theorem finsum_loop_degrees {I D Q V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (S : I → D × Q → ℕ → V) (c : ℕ → I → D × Q → ℂ) (N : ℕ) (T : Finset (D × Q))
    (hc : ∀ k t p, c k t p ≠ 0 → k < N ∧ p ∈ T) (z : ℤ) :
    ∑ᶠ q : D × ℕ × I × Q, (if z ≤ (q.2.1 : ℤ) then
        c q.2.1 q.2.2.1 (q.1, q.2.2.2) • S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) =
      ∑ k ∈ Finset.range N, if z ≤ (k : ℤ) then
        ∑ t, ∑ᶠ p, c k t p • S t p ((k : ℤ) - z).toNat else 0 := by
  rw [finsum_bulk_index _ N T]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : z ≤ (k : ℤ)
    · rw [if_pos h]
      exact Finset.sum_congr rfl fun t _ => finsum_congr fun p => if_pos h
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun t _ => finsum_eq_zero_of_forall_eq_zero fun p => if_neg h
  · intro d k t P h
    refine hc k t (d, P) fun h0 => h ?_
    show (if z ≤ (k : ℤ) then c k t (d, P) • S t (d, P) ((k : ℤ) - z).toNat else 0) = 0
    rw [h0, zero_smul, ite_self]

variable {L J I D V : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I] [Fintype I]
    [AddCommMonoid D] [Finset.HasAntidiagonal D] [AddCommGroup V] [Module ℂ V]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (e : D → L) (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ) (w : ℕ → I → L × (J →₀ ℕ) → ℂ)
    (Q : I → I → D × (I →₀ ℕ) → I → ℂ) (η : L →+ ℂ) (ξ : I → ℂ)

local notation "𝓛" => bulkLift θ A hA 0 0
local notation "𝒳" => bulkClassMonomial θ A hA 0 e χ x

/-- The divisor derivative of a solution value: if the fundamental solution `S` satisfies the
differential equation in the bulk directions and the divisor equation in the direction `ξ`, then the
weight `η` of the Novikov exponent (one loop mode higher) plus the multiplication by the divisor class
turns the value of `w` into the value of `z η w + (η τ + ξ) ⋆_τ w`. -/
theorem divisorValue_sum (ϑ : I → ℤ) (S : I → D × (I →₀ ℕ) → ℕ → V) (μ : V →ₗ[ℂ] V)
    (W V' : ℕ → I → L × (J →₀ ℕ) → ℂ)
    (he : ∀ d, (e d, 0) ∈ A) (hadd : ∀ d d', e (d + d') = e d + e d')
    (hχ : ∀ d d', χ (d + d') = χ d * χ d') (hfib : ∀ l : L, {d | e d = l}.Finite)
    (hx : ∀ i s, s ∉ A → x i s = 0) (hx0 : ∀ i, x i 0 = 0)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (hw : ∀ k t s, s ∉ A → w k t s = 0)
    (hwfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ t, w k t s = 0)
    (hS0 : ∀ t p, p ≠ 0 → S t p 0 = 0)
    (hQDE : ∀ i t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      (fourierLeftBulkCoefficient ϑ i P : ℂ) • S t (d, P + Finsupp.single i 1) (n + 1) =
        ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
          ((-1 : ℂ) ^ bulkCrossExp ϑ PP.1 PP.2) •
            ∑ o, Q i t (dd.1, PP.1) o • S o (dd.2, PP.2) n)
    (hDiv : ∀ t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      ∑ i, (ξ i * (fourierLeftBulkCoefficient ϑ i P : ℂ)) • S t (d, P + Finsupp.single i 1) (n + 1) =
        η (e d) • S t (d, P) (n + 1) + μ (S t (d, P) n))
    (hWfin : ∀ s, ∃ M, ∀ k, M ≤ k → ∀ o, W k o s = 0)
    (hW : ∀ k o l m, (∀ j, Odd (θ j) → m j ≤ 1) → W k o (l, m) =
      ∑ᶠ q : I × I × (D × (I →₀ ℕ)), Q q.2.1 q.1 q.2.2 o * (𝓛 (w k q.1) *
        𝓛 (fun s => η s.1 * x q.2.1 s + if s = 0 then ξ q.2.1 else 0) * 𝒳 q.2.2).coeff ((l, 0), m))
    (hVA : ∀ k t s, s ∉ A → V' k t s = 0)
    (hV : ∀ k t (s : L × (J →₀ ℕ)), (∀ j, Odd (θ j) → s.2 j ≤ 1) →
      V' k t s = (if k = 0 then 0 else η s.1 * w (k - 1) t s) + W k t s)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    η l • (∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z - 1 ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ (w q.2.1 q.2.2.1 :: (q.2.2.2.toMultiset.sort (· ≤ ·)).map x)
            (l - e q.1, m)) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - (z - 1)).toNat else 0)) +
      μ (∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ (w q.2.1 q.2.2.1 :: (q.2.2.2.toMultiset.sort (· ≤ ·)).map x)
            (l - e q.1, m)) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0)) =
      ∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
        (χ q.1 * bulkFamilyProdList θ (V' q.2.1 q.2.2.1 ::
            (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
          S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0) := by
  let s₀ : (L × ℕ) × (J →₀ ℕ) := ((l, 0), m)
  have he0 : e 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  -- every word is a coefficient of a product of series
  have hgr : ∀ (F : L × (J →₀ ℕ) → ℂ), (∀ s, s ∉ A → F s = 0) → ∀ d (P : I →₀ ℕ),
      χ d * bulkFamilyProdList θ (F :: (P.toMultiset.sort (· ≤ ·)).map x) (l - e d, m) =
        (𝓛 F * 𝒳 (d, P)).coeff s₀ := fun F hF d P =>
    bulkGrouped_coeff_shift θ A hA e χ x 0 0 he hx F
      (fun s hs => hF s (by rwa [smul_zero, add_zero] at hs)) d P l m hm
  obtain ⟨Φ, hΦ⟩ := bulkClassMonomial_mul_finite θ A hA 0 e χ hfib x hx0 s₀
  let a : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k t p => (𝓛 (w k t) * 𝒳 p).coeff s₀
  let a' : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k t p => (𝓛 (fun s => η s.1 * w k t s) * 𝒳 p).coeff s₀
  let b : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k t p => (𝓛 (W k t) * 𝒳 p).coeff s₀
  obtain ⟨M₁, hM₁⟩ := TwistSeries.eventually_mul (fun k t => 𝓛 (w k t)) (fun s => by
    obtain ⟨M, hM⟩ := hwfin (s.1.1, s.2)
    refine ⟨M, fun k hk t => ?_⟩
    rw [bulkLift_coeff, hM k hk t, ite_self]) s₀
  obtain ⟨M₂, hM₂⟩ := TwistSeries.eventually_mul (fun k t => 𝓛 (fun s => η s.1 * w k t s)) (fun s => by
    obtain ⟨M, hM⟩ := hwfin (s.1.1, s.2)
    refine ⟨M, fun k hk t => ?_⟩
    rw [bulkLift_coeff, hM k hk t, mul_zero, ite_self]) s₀
  obtain ⟨M₃, hM₃⟩ := TwistSeries.eventually_mul (fun k t => 𝓛 (W k t)) (fun s => by
    obtain ⟨M, hM⟩ := hWfin (s.1.1, s.2)
    refine ⟨M, fun k hk t => ?_⟩
    rw [bulkLift_coeff, hM k hk t, ite_self]) s₀
  obtain ⟨N, h₁, h₂, h₃⟩ : ∃ N, M₁ ≤ N ∧ M₂ ≤ N ∧ M₃ ≤ N :=
    ⟨max M₁ (max M₂ M₃), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have ha : ∀ k t p, a k t p ≠ 0 → k < N ∧ p ∈ Φ := fun k t p h =>
    ⟨not_le.mp fun hk => h (hM₁ k (h₁.trans hk) t _), by_contra fun hp => h (hΦ p hp _)⟩
  have ha' : ∀ k t p, a' k t p ≠ 0 → k < N ∧ p ∈ Φ := fun k t p h =>
    ⟨not_le.mp fun hk => h (hM₂ k (h₂.trans hk) t _), by_contra fun hp => h (hΦ p hp _)⟩
  have hb : ∀ k t p, b k t p ≠ 0 → k < N ∧ p ∈ Φ := fun k t p h =>
    ⟨not_le.mp fun hk => h (hM₃ k (h₃.trans hk) t _), by_contra fun hp => h (hΦ p hp _)⟩
  -- the coefficients of the new section
  let r : ℕ → I → D × (I →₀ ℕ) → ℂ := fun k t p => (if k = 0 then 0 else a' (k - 1) t p) + b k t p
  have hlV : ∀ k t, 𝓛 (V' k t) = 𝓛 (fun s => (if k = 0 then 0 else η s.1 * w (k - 1) t s) + W k t s) := by
    intro k t
    refine TwistSeries.ext_of_mem fun s _ hg => ?_
    rw [bulkLift_coeff, bulkLift_coeff,
      hV k t (s.1.1, s.2) ((bulkTwist_good θ A hA 0 _).mp hg)]
  have hr : ∀ k t d P, χ d * bulkFamilyProdList θ (V' k t ::
      (P.toMultiset.sort (· ≤ ·)).map x) (l - e d, m) = r k t (d, P) := by
    intro k t d P
    rw [hgr _ (hVA k t) d P, hlV]
    by_cases hk : k = 0
    · subst hk
      have h1 : (fun s => (if (0 : ℕ) = 0 then (0 : ℂ) else η s.1 * w (0 - 1) t s) + W 0 t s) = W 0 t :=
        funext fun s => by rw [if_pos rfl, zero_add]
      rw [h1]
      show _ = (if (0 : ℕ) = 0 then (0 : ℂ) else _) + b 0 t (d, P)
      rw [if_pos rfl, zero_add]
    · have h1 : (fun s => (if k = 0 then (0 : ℂ) else η s.1 * w (k - 1) t s) + W k t s) =
          fun s => η s.1 * w (k - 1) t s + W k t s := funext fun s => by rw [if_neg hk]
      rw [h1, bulkLift_add, add_mul, TwistSeries.coeff_add]
      show _ = (if k = 0 then (0 : ℂ) else _) + b k t (d, P)
      rw [if_neg hk]
  have hrN : ∀ k t p, r k t p ≠ 0 → k < N + 1 ∧ p ∈ Φ := by
    intro k t p h
    by_cases h1 : b k t p = 0
    · have h2 : (if k = 0 then 0 else a' (k - 1) t p) ≠ 0 := fun h2 => h (by
        show (if k = 0 then 0 else a' (k - 1) t p) + b k t p = 0
        rw [h1, h2, add_zero])
      have hk : k ≠ 0 := fun hk => h2 (if_pos hk)
      rw [if_neg hk] at h2
      obtain ⟨h3, h4⟩ := ha' _ t p h2
      exact ⟨by omega, h4⟩
    · exact ⟨(hb k t p h1).1.trans (Nat.lt_succ_self N), (hb k t p h1).2⟩
  -- the values at a loop mode
  let U : (I → D × (I →₀ ℕ) → ℂ) → ℕ → V := fun c n => ∑ t, ∑ᶠ p, c t p • S t p n
  have hUadd : ∀ (c c' : I → D × (I →₀ ℕ) → ℂ) n, (∀ t p, c t p ≠ 0 → p ∈ Φ) →
      (∀ t p, c' t p ≠ 0 → p ∈ Φ) → U (fun t p => c t p + c' t p) n = U c n + U c' n := by
    intro c c' n hc hc'
    refine (Finset.sum_congr rfl fun t _ => ?_).trans Finset.sum_add_distrib
    rw [← finsum_add_distrib]
    · exact finsum_congr fun p => add_smul _ _ _
    · exact Φ.finite_toSet.subset fun p hp => hc t p (left_ne_zero_of_smul hp)
    · exact Φ.finite_toSet.subset fun p hp => hc' t p (left_ne_zero_of_smul hp)
  have hU0 : ∀ n, U (fun _ _ => 0) n = 0 := fun n =>
    Finset.sum_eq_zero fun t _ => finsum_eq_zero_of_forall_eq_zero fun p => zero_smul _ _
  have hLa : ∀ z : ℤ, (∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
      (χ q.1 * bulkFamilyProdList θ (w q.2.1 q.2.2.1 :: (q.2.2.2.toMultiset.sort (· ≤ ·)).map x)
          (l - e q.1, m)) •
        S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0)) =
      ∑ k ∈ Finset.range N, if z ≤ (k : ℤ) then U (a k) ((k : ℤ) - z).toNat else 0 := fun z =>
    (finsum_congr fun q => by rw [hgr _ (hw _ _) q.1 q.2.2.2]).trans
      (finsum_loop_degrees S a N Φ ha z)
  have hRr : (∑ᶠ q : D × ℕ × I × (I →₀ ℕ), (if z ≤ (q.2.1 : ℤ) then
      (χ q.1 * bulkFamilyProdList θ (V' q.2.1 q.2.2.1 ::
          (q.2.2.2.toMultiset.sort (· ≤ ·)).map x) (l - e q.1, m)) •
        S q.2.2.1 (q.1, q.2.2.2) ((q.2.1 : ℤ) - z).toNat else 0)) =
      ∑ k ∈ Finset.range (N + 1), if z ≤ (k : ℤ) then U (r k) ((k : ℤ) - z).toNat else 0 :=
    (finsum_congr fun q => by rw [hr q.2.1 q.2.2.1 q.1 q.2.2.2]).trans
      (finsum_loop_degrees S r (N + 1) Φ hrN z)
  -- one loop degree
  have hloop : ∀ k : ℕ, η l • (if z - 1 ≤ (k : ℤ) then U (a k) ((k : ℤ) - (z - 1)).toNat else 0) +
      μ (if z ≤ (k : ℤ) then U (a k) ((k : ℤ) - z).toNat else 0) =
      (if z - 1 ≤ (k : ℤ) then U (a' k) ((k : ℤ) - (z - 1)).toNat else 0) +
        if z ≤ (k : ℤ) then U (b k) ((k : ℤ) - z).toNat else 0 := by
    intro k
    by_cases hz : z ≤ (k : ℤ)
    · have hz' : z - 1 ≤ (k : ℤ) := by omega
      have hn : ((k : ℤ) - (z - 1)).toNat = ((k : ℤ) - z).toNat + 1 := by omega
      rw [if_pos hz, if_pos hz, if_pos hz', if_pos hz', hn]
      exact divisorLoop_succ θ A hA e χ x (w k) Q η ξ ϑ S μ (W k) he hadd hχ hfib hx0 hpar hQDE hDiv
        (fun o l m _ hm => hW k o l m hm) l m _
    · rw [if_neg hz, if_neg hz, map_zero, add_zero, add_zero]
      by_cases hz' : z - 1 ≤ (k : ℤ)
      · have hn : ((k : ℤ) - (z - 1)).toNat = 0 := by omega
        rw [if_pos hz', if_pos hz', hn]
        exact divisorLoop_zero θ A hA e χ x (w k) η ϑ S he0 hpar hS0 l m
      · rw [if_neg hz', if_neg hz', smul_zero]
  have hrU : ∀ k : ℕ, (if z ≤ (k : ℤ) then U (r k) ((k : ℤ) - z).toNat else 0) =
      (if z ≤ (k : ℤ) then U (fun t p => if k = 0 then 0 else a' (k - 1) t p) ((k : ℤ) - z).toNat
        else 0) + if z ≤ (k : ℤ) then U (b k) ((k : ℤ) - z).toNat else 0 := by
    intro k
    by_cases hz : z ≤ (k : ℤ)
    · rw [if_pos hz, if_pos hz, if_pos hz]
      refine hUadd _ _ _ (fun t p h => ?_) fun t p h => (hb k t p h).2
      have hk : k ≠ 0 := fun hk => h (if_pos hk)
      rw [if_neg hk] at h
      exact (ha' _ t p h).2
    · rw [if_neg hz, if_neg hz, if_neg hz, add_zero]
  rw [hLa, hLa, hRr, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ => hloop k, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ => hrU k, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h0 : (if z ≤ ((0 : ℕ) : ℤ) then U (fun t p => if (0 : ℕ) = 0 then 0 else a' (0 - 1) t p)
        (((0 : ℕ) : ℤ) - z).toNat else 0) = 0 := by
      have h1 : (fun (t : I) (p : D × (I →₀ ℕ)) => if (0 : ℕ) = 0 then (0 : ℂ) else a' (0 - 1) t p) =
          fun _ _ => 0 := funext fun t => funext fun p => if_pos rfl
      rw [h1, hU0, ite_self]
    rw [Finset.sum_range_succ', h0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (fun (t : I) (p : D × (I →₀ ℕ)) => if k + 1 = 0 then (0 : ℂ) else a' (k + 1 - 1) t p) =
        a' k := funext fun t => funext fun p => if_neg (Nat.succ_ne_zero k)
    have hn : (((k + 1 : ℕ) : ℤ) - z).toNat = ((k : ℤ) - (z - 1)).toNat := by
      omega
    rw [h1, hn]
    exact if_congr (by omega) rfl rfl
  · have h1 : b N = fun _ _ => 0 := funext fun t => funext fun p => by
      by_contra h
      exact lt_irrefl _ (hb N t p h).1
    rw [Finset.sum_range_succ, h1, hU0, ite_self, add_zero]

end HodgeAtoms
