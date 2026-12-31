module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public section

open scoped Classical

namespace HodgeAtoms

/-- A finite sum over pairs may be taken by first fixing the sum of the pair. -/
theorem finsum_antidiagonal_prod {D Q V : Type*} [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [AddCommMonoid Q] [Finset.HasAntidiagonal Q] [AddCommMonoid V] (g : D × Q → D × Q → V)
    (T : Finset ((D × Q) × (D × Q))) (hT : ∀ p q, g p q ≠ 0 → (p, q) ∈ T) :
    ∑ᶠ e : D × Q, ∑ dd ∈ Finset.antidiagonal e.1, ∑ PP ∈ Finset.antidiagonal e.2,
        g (dd.1, PP.1) (dd.2, PP.2) = ∑ r ∈ T, g r.1 r.2 := by
  let ι : (D × D) × (Q × Q) → (D × Q) × (D × Q) := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
  have hι : Function.Injective ι := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
    have h1 : a = a' := congrArg (fun q => q.1.1) h
    have h2 : c = c' := congrArg (fun q => q.1.2) h
    have h3 : b = b' := congrArg (fun q => q.2.1) h
    have h4 : d = d' := congrArg (fun q => q.2.2) h
    rw [h1, h2, h3, h4]
  let s : (D × Q) × (D × Q) → D × Q := fun r => r.1 + r.2
  have hfib : ∀ e : D × Q, ∑ dd ∈ Finset.antidiagonal e.1, ∑ PP ∈ Finset.antidiagonal e.2,
      g (dd.1, PP.1) (dd.2, PP.2) = ∑ r ∈ T with s r = e, g r.1 r.2 := by
    intro e
    have h1 : ∑ dd ∈ Finset.antidiagonal e.1, ∑ PP ∈ Finset.antidiagonal e.2,
        g (dd.1, PP.1) (dd.2, PP.2) =
        ∑ r ∈ (Finset.antidiagonal e.1 ×ˢ Finset.antidiagonal e.2).image ι, g r.1 r.2 := by
      rw [Finset.sum_image hι.injOn, Finset.sum_product]
    rw [h1]
    symm
    refine Finset.sum_subset ?_ ?_
    · rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩ hr
      have hr2 : (a, c) + (b, d) = e := (Finset.mem_filter.mp hr).2
      refine Finset.mem_image.mpr ⟨((a, b), (c, d)), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_antidiagonal.mpr (congrArg Prod.fst hr2)
      · exact Finset.mem_antidiagonal.mpr (congrArg Prod.snd hr2)
    · intro r hr hr'
      by_contra h0
      obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hq, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      refine hr' (Finset.mem_filter.mpr ⟨hT _ _ h0, ?_⟩)
      exact Prod.ext (Finset.mem_antidiagonal.mp hq1) (Finset.mem_antidiagonal.mp hq2)
  rw [finsum_congr hfib, finsum_eq_sum_of_support_subset (s := T.image s)]
  · exact Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem s hr) _
  · intro e he
    obtain ⟨r, hr, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr1, hr2⟩)

/-- A sum over an index type may be taken over the source of an injective map whose range contains
all contributing indices. -/
theorem finsum_eq_finsum_comp_of_support {α β V : Type*} [AddCommMonoid V] (φ : α → β)
    (hφ : Function.Injective φ) (h : β → V) (hs : ∀ b, h b ≠ 0 → ∃ a, φ a = b) :
    ∑ᶠ b, h b = ∑ᶠ a, h (φ a) := by
  rw [← finsum_mem_range hφ, finsum_mem_def]
  exact finsum_congr fun b => (congrFun (Set.indicator_eq_self.mpr fun b hb => hs b hb) b).symm

section

variable {I D V M : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid D] [Finset.HasAntidiagonal D]
  [AddCommGroup V] [Module ℂ V] [AddCommMonoid M] {T : TwistData M} (s₀ : M) (ϑ : I → ℤ)
  (u y : I → TwistSeries T) (X : D × (I →₀ ℕ) → TwistSeries T)
  (Q : I → I → D × (I →₀ ℕ) → I → ℂ) (S : I → D × (I →₀ ℕ) → ℕ → V)

/-- The term of the derivative of a monomial at a monomial with one letter added, expressed by the
differential equation of `S`. -/
theorem bulkStarSum_term
    (hXmul : ∀ p q, X p * X q = ((-1 : ℂ) ^ bulkCrossExp ϑ p.2 q.2) • X (p + q))
    (hXsq : ∀ p, (∃ i, Odd (ϑ i) ∧ 1 < p.2 i) → X p = 0)
    (hQDE : ∀ i t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      (fourierLeftBulkCoefficient ϑ i P : ℂ) • S t (d, P + Finsupp.single i 1) (n + 1) =
        ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
          ((-1 : ℂ) ^ bulkCrossExp ϑ PP.1 PP.2) •
            ∑ o, Q i t (dd.1, PP.1) o • S o (dd.2, PP.2) n)
    (n : ℕ) (t j : I) (d : D) (P : I →₀ ℕ) :
    (if ∀ l, Odd (ϑ l) → (P + Finsupp.single j 1 : I →₀ ℕ) l ≤ 1 then
        superDerivCoeff ϑ (P + Finsupp.single j 1) j *
          (u t * y j * X (d, P + Finsupp.single j 1 - Finsupp.single j 1)).coeff s₀ else 0) •
      S t (d, P + Finsupp.single j 1) (n + 1) =
    ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P, ∑ o,
      (Q j t (dd.1, PP.1) o * (u t * y j * X (dd.1, PP.1) * X (dd.2, PP.2)).coeff s₀) •
        S o (dd.2, PP.2) n := by
  rw [add_tsub_cancel_right]
  have hcoef : ∀ dd ∈ Finset.antidiagonal d, ∀ PP ∈ Finset.antidiagonal P,
      (u t * y j * X (dd.1, PP.1) * X (dd.2, PP.2)).coeff s₀ =
        (-1 : ℂ) ^ bulkCrossExp ϑ PP.1 PP.2 * (u t * y j * X (d, P)).coeff s₀ := by
    intro dd hdd PP hPP
    have e1 : ((dd.1, PP.1) : D × (I →₀ ℕ)) + (dd.2, PP.2) = (d, P) :=
      Prod.ext (Finset.mem_antidiagonal.mp hdd) (Finset.mem_antidiagonal.mp hPP)
    rw [mul_assoc (u t * y j), hXmul, e1, mul_smul_comm, TwistSeries.coeff_smul]
  have hlead : (if ∀ l, Odd (ϑ l) → (P + Finsupp.single j 1 : I →₀ ℕ) l ≤ 1 then
        superDerivCoeff ϑ (P + Finsupp.single j 1) j * (u t * y j * X (d, P)).coeff s₀ else 0) =
      (u t * y j * X (d, P)).coeff s₀ * (fourierLeftBulkCoefficient ϑ j P : ℂ) := by
    split_ifs with hsq
    · rw [superDerivCoeff_add_single ϑ P j hsq, mul_comm]
    · have h0 : fourierLeftBulkCoefficient ϑ j P = 0 := by
        rw [fourierLeftBulkCoefficient_def]
        refine if_pos ?_
        by_contra hne
        refine hsq fun l hl => not_lt.mp fun hlt => hne ⟨l, hl, ?_⟩
        rwa [Finsupp.add_apply] at hlt
      rw [h0, Int.cast_zero, mul_zero]
  rw [hlead, mul_smul]
  by_cases hP : ∀ l, Odd (ϑ l) → P l ≤ 1
  · rw [hQDE j t d P n hP, Finset.smul_sum]
    refine Finset.sum_congr rfl fun dd hdd => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun PP hPP => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hcoef dd hdd PP hPP, smul_smul, smul_smul]
    congr 1
    ring
  · have h0 : (u t * y j * X (d, P)).coeff s₀ = 0 := by
      have hX : X (d, P) = 0 := hXsq _ (by
        by_contra hne
        exact hP fun l hl => not_lt.mp fun hlt => hne ⟨l, hl, hlt⟩)
      rw [hX, mul_zero, TwistSeries.coeff_zero]
    rw [h0, zero_smul]
    refine (Finset.sum_eq_zero fun dd hdd => Finset.sum_eq_zero fun PP hPP =>
      Finset.sum_eq_zero fun o _ => ?_).symm
    rw [hcoef dd hdd PP hPP, h0, mul_zero, mul_zero, zero_smul]

/-- The contribution of the derivatives of the letters: by the differential equation of `S`, the
derivative terms of all monomials are the terms of the product series `W`. -/
theorem bulkStarSum (W : I → TwistSeries T)
    (hXmul : ∀ p q, X p * X q = ((-1 : ℂ) ^ bulkCrossExp ϑ p.2 q.2) • X (p + q))
    (hXsq : ∀ p, (∃ i, Odd (ϑ i) ∧ 1 < p.2 i) → X p = 0)
    (Φ : Finset (D × (I →₀ ℕ))) (hΦ : ∀ p ∉ Φ, ∀ f, (f * X p).coeff s₀ = 0)
    (hW : ∀ o p, (W o * X p).coeff s₀ = ∑ᶠ w : I × I × (D × (I →₀ ℕ)),
      Q w.2.1 w.1 w.2.2 o * (u w.1 * y w.2.1 * X w.2.2 * X p).coeff s₀)
    (hQDE : ∀ i t d (P : I →₀ ℕ) n, (∀ l, Odd (ϑ l) → P l ≤ 1) →
      (fourierLeftBulkCoefficient ϑ i P : ℂ) • S t (d, P + Finsupp.single i 1) (n + 1) =
        ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
          ((-1 : ℂ) ^ bulkCrossExp ϑ PP.1 PP.2) •
            ∑ o, Q i t (dd.1, PP.1) o • S o (dd.2, PP.2) n)
    (n : ℕ) :
    ∑ t, ∑ᶠ p : D × (I →₀ ℕ),
        (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then ∑ j, superDerivCoeff ϑ p.2 j *
          (u t * y j * X (p.1, p.2 - Finsupp.single j 1)).coeff s₀ else 0) • S t p (n + 1) =
      ∑ o, ∑ᶠ p : D × (I →₀ ℕ), (W o * X p).coeff s₀ • S o p n := by
  let Ψ : Finset (D × (I →₀ ℕ)) := Φ.biUnion fun e =>
    (Finset.antidiagonal e.1 ×ˢ Finset.antidiagonal e.2).biUnion fun r =>
      {(r.1.1, r.2.1), (r.1.2, r.2.2)}
  have hΨ : ∀ t j p q, (u t * y j * X p * X q).coeff s₀ ≠ 0 → p ∈ Ψ ∧ q ∈ Ψ := by
    rintro t j ⟨d, P⟩ ⟨d', P'⟩ h
    rw [mul_assoc (u t * y j), hXmul, mul_smul_comm, TwistSeries.coeff_smul] at h
    have h1 : ((d, P) : D × (I →₀ ℕ)) + (d', P') ∈ Φ := by
      by_contra h1
      exact h (by rw [hΦ _ h1, mul_zero])
    have h2 : ((d, d'), (P, P')) ∈
        Finset.antidiagonal (d + d') ×ˢ Finset.antidiagonal (P + P') :=
      Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr rfl, Finset.mem_antidiagonal.mpr rfl⟩
    constructor
    · exact Finset.mem_biUnion.mpr ⟨_, h1, Finset.mem_biUnion.mpr
        ⟨_, h2, Finset.mem_insert_self _ _⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨_, h1, Finset.mem_biUnion.mpr
        ⟨_, h2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
  let g : I → I → I → D × (I →₀ ℕ) → D × (I →₀ ℕ) → V := fun t j o p q =>
    (Q j t p o * (u t * y j * X p * X q).coeff s₀) • S o q n
  have hg : ∀ t j o p q, g t j o p q ≠ 0 → p ∈ Ψ ∧ q ∈ Ψ := fun t j o p q h =>
    hΨ t j p q fun h0 => h (by
      show (Q j t p o * (u t * y j * X p * X q).coeff s₀) • S o q n = 0
      rw [h0, mul_zero, zero_smul])
  let h : I → I → D × (I →₀ ℕ) → V := fun t j p =>
    (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then superDerivCoeff ϑ p.2 j *
      (u t * y j * X (p.1, p.2 - Finsupp.single j 1)).coeff s₀ else 0) • S t p (n + 1)
  let φ : I → D × (I →₀ ℕ) → D × (I →₀ ℕ) := fun j p => (p.1, p.2 + Finsupp.single j 1)
  have hφ : ∀ j, Function.Injective (φ j) := by
    rintro j ⟨d, P⟩ ⟨d', P'⟩ he
    have h1 : d = d' := congrArg Prod.fst he
    have h2 : P + Finsupp.single j 1 = P' + Finsupp.single j 1 := congrArg Prod.snd he
    rw [h1, add_right_cancel h2]
  have hh : ∀ t j p, h t j p ≠ 0 → ∃ p' ∈ Φ, φ j p' = p := by
    rintro t j ⟨d, P⟩ hne
    have h1 : ∀ l, Odd (ϑ l) → P l ≤ 1 := by
      by_contra h1
      exact hne ((congrArg (· • S t (d, P) (n + 1)) (if_neg h1)).trans (zero_smul _ _))
    have h2 : superDerivCoeff ϑ P j *
        (u t * y j * X (d, P - Finsupp.single j 1)).coeff s₀ ≠ 0 := by
      intro h2
      exact hne ((congrArg (· • S t (d, P) (n + 1)) ((if_pos h1).trans h2)).trans (zero_smul _ _))
    have h3 : P j ≠ 0 := by
      intro h3
      exact h2 (by rw [superDerivCoeff_eq_zero ϑ P j h3, zero_mul])
    refine ⟨(d, P - Finsupp.single j 1), ?_, ?_⟩
    · by_contra h4
      exact h2 (by rw [hΦ _ h4, mul_zero])
    · refine Prod.ext rfl ?_
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h3))
  have hA : ∀ t j, ∑ᶠ p, h t j p = ∑ p ∈ Ψ, ∑ q ∈ Ψ, ∑ o, g t j o p q := by
    intro t j
    have h1 : ∑ᶠ p, h t j p = ∑ᶠ p, h t j (φ j p) :=
      finsum_eq_finsum_comp_of_support (φ j) (hφ j) (h t j)
        fun p hp => (hh t j p hp).imp fun _ h => h.2
    have h2 : ∀ p : D × (I →₀ ℕ), h t j (φ j p) = ∑ dd ∈ Finset.antidiagonal p.1,
        ∑ PP ∈ Finset.antidiagonal p.2, ∑ o, g t j o (dd.1, PP.1) (dd.2, PP.2) :=
      fun p => bulkStarSum_term s₀ ϑ u y X Q S hXmul hXsq hQDE n t j p.1 p.2
    have h3 := finsum_antidiagonal_prod (fun p q => ∑ o, g t j o p q) (Ψ ×ˢ Ψ) fun p q hpq => by
      obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpq
      exact Finset.mem_product.mpr (hg t j o p q ho)
    exact h1.trans ((finsum_congr h2).trans (h3.trans (Finset.sum_product _ _ _)))
  have hL : ∀ t, ∑ᶠ p : D × (I →₀ ℕ),
        (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then ∑ j, superDerivCoeff ϑ p.2 j *
          (u t * y j * X (p.1, p.2 - Finsupp.single j 1)).coeff s₀ else 0) • S t p (n + 1) =
      ∑ j, ∑ p ∈ Ψ, ∑ q ∈ Ψ, ∑ o, g t j o p q := by
    intro t
    have h1 : ∀ p : D × (I →₀ ℕ), (if ∀ l, Odd (ϑ l) → p.2 l ≤ 1 then ∑ j,
        superDerivCoeff ϑ p.2 j * (u t * y j * X (p.1, p.2 - Finsupp.single j 1)).coeff s₀
          else 0) • S t p (n + 1) = ∑ j, h t j p := by
      intro p
      by_cases hp : ∀ l, Odd (ϑ l) → p.2 l ≤ 1
      · rw [if_pos hp, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ =>
          (congrArg (· • S t p (n + 1)) (if_pos hp)).symm
      · rw [if_neg hp, zero_smul]
        exact (Finset.sum_eq_zero fun j _ =>
          (congrArg (· • S t p (n + 1)) (if_neg hp)).trans (zero_smul _ _)).symm
    rw [finsum_congr h1, finsum_sum_comm _ _ fun j _ =>
      ((Φ.finite_toSet.image (φ j)).subset fun p hp => by
        obtain ⟨p', hp', e⟩ := hh t j p hp
        exact ⟨p', Finset.mem_coe.mpr hp', e⟩)]
    exact Finset.sum_congr rfl fun j _ => hA t j
  have hR : ∀ o, ∑ᶠ p : D × (I →₀ ℕ), (W o * X p).coeff s₀ • S o p n =
      ∑ t, ∑ j, ∑ p ∈ Ψ, ∑ q ∈ Ψ, g t j o p q := by
    intro o
    have h1 : ∀ q, (W o * X q).coeff s₀ • S o q n = ∑ t, ∑ j, ∑ p ∈ Ψ, g t j o p q := by
      intro q
      rw [hW o q, finsum_eq_sum_of_support_subset
        (s := Finset.univ ×ˢ (Finset.univ ×ˢ Ψ)), Finset.sum_product, Finset.sum_smul]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_product, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_smul]
      · rintro ⟨t, j, p⟩ hw
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
        refine (hΨ t j p q fun h0 => hw ?_).1
        show Q j t p o * (u t * y j * X p * X q).coeff s₀ = 0
        rw [h0, mul_zero]
    rw [finsum_congr h1, finsum_eq_sum_of_support_subset (s := Ψ), Finset.sum_comm]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    · intro q hq
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      exact Finset.mem_coe.mpr (hg t j o p q hp).2
  rw [Finset.sum_congr rfl fun t _ => hL t, Finset.sum_congr rfl fun o _ => hR o]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end

end HodgeAtoms
