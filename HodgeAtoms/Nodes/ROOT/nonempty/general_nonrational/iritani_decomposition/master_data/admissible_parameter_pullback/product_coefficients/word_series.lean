module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
public import Mathlib.Algebra.Order.Antidiag.Finsupp

public section

open scoped Classical BigOperators

namespace HodgeAtoms

/-- The coefficient of a profile on the even letters `D`: the product over `d ∈ D` of
`pair d ^ Q d / (Q d)!`. -/
noncomputable def evenProfileCoeff {ι : Type*} [DecidableEq ι] (D : Finset ι) (pair : ι → ℂ)
    (Q : ι →₀ ℕ) : ℂ :=
  ∏ d ∈ D, (pair d) ^ Q d / ((Q d).factorial : ℂ)

/-- The finite exponential identity of the word series: for supercommuting homogeneous letters
`x`, a set `D` of even letters, and a profile `P`, the truncated exponential of
`∑ d ∈ D, pair d • x d` times the sorted monomial of `P` equals the sum over all profiles `Q`
on `D` of the factorial-weighted sorted monomial of `P + Q`. -/
theorem truncExp_mul_superMonomial
    {R : Type*} [Ring R] [Algebra ℂ R]
    {ι : Type*} [DecidableEq ι] [LinearOrder ι]
    (θ : ι → ℤ) (x : ι → R)
    (hx : ∀ i j, x i * x j = superSwapSign θ i j • (x j * x i))
    (D : Finset ι) (hDeven : ∀ d ∈ D, ¬ Odd (θ d))
    (pair : ι → ℂ) (P : ι →₀ ℕ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), ((r.factorial : ℂ)⁻¹) •
        (∑ d ∈ D, pair d • x d) ^ r) * superMonomial x P =
      ∑ r ∈ Finset.range (n + 1),
        ∑ Q ∈ D.finsuppAntidiag r,
          evenProfileCoeff D pair Q • superMonomial x (P + Q) := by
  classical
  have hsingle : ∀ d : ι, superMonomial x (Finsupp.single d 1) = x d := by
    intro d
    have h := superMonomial_add_single_of_le x (0 : ι →₀ ℕ) d
      (fun j hj => absurd hj (by simp))
    simpa [superMonomial_zero, mul_one] using h
  have hcross_zero : ∀ (Q P' : ι →₀ ℕ),
      (∀ k, Q k ≠ 0 → ¬ Odd (θ k)) → bulkCrossExp θ Q P' = 0 := by
    intro Q P' hQ
    rw [bulkCrossExp_def]
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : ¬ Odd (θ j) := hQ j (Finsupp.mem_support_iff.mp hj)
    have hinner : (∑ k ∈ P'.support,
        (if Odd (θ j) ∧ Odd (θ k) ∧ k < j then P' k else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hnot]
    rw [hinner, mul_zero]
  have hM_mul_single : ∀ (Q : ι →₀ ℕ) (d : ι),
      (∀ k, Q k ≠ 0 → ¬ Odd (θ k)) →
      superMonomial x Q * x d = superMonomial x (Q + Finsupp.single d 1) := by
    intro Q d hQ
    rw [← hsingle d, superMonomial_mul θ x hx Q (Finsupp.single d 1),
      hcross_zero Q (Finsupp.single d 1) hQ, pow_zero, one_smul]
  have hQeven_of_mem : ∀ {r : ℕ} {Q : ι →₀ ℕ}, Q ∈ D.finsuppAntidiag r →
      ∀ k, Q k ≠ 0 → ¬ Odd (θ k) := by
    intro r Q hQ k hk
    have hsupp : Q.support ⊆ D := (Finset.mem_finsuppAntidiag'.mp hQ).2
    exact hDeven k (hsupp (Finsupp.mem_support_iff.mpr hk))
  have hcoeff_single : ∀ (Q : ι →₀ ℕ) (d : ι), d ∈ D →
      evenProfileCoeff D pair Q * pair d =
        ((Q d + 1 : ℕ) : ℂ) * evenProfileCoeff D pair (Q + Finsupp.single d 1) := by
    intro Q d hd
    unfold evenProfileCoeff
    let Q' : ι →₀ ℕ := Q + Finsupp.single d 1
    change (∏ i ∈ D, (pair i) ^ Q i / ((Q i).factorial : ℂ)) * pair d =
      ((Q d + 1 : ℕ) : ℂ) * ∏ i ∈ D, (pair i) ^ Q' i / ((Q' i).factorial : ℂ)
    have hrest : ∀ i ∈ D.erase d,
        (pair i) ^ Q' i / ((Q' i).factorial : ℂ) =
          (pair i) ^ Q i / ((Q i).factorial : ℂ) := by
      intro i hi
      have hne : i ≠ d := Finset.ne_of_mem_erase hi
      have hQ'i : Q' i = Q i := by
        simp only [Q', Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
      rw [hQ'i]
    rw [← Finset.mul_prod_erase D (fun i => (pair i) ^ Q i / ((Q i).factorial : ℂ)) hd]
    rw [← Finset.mul_prod_erase D (fun i => (pair i) ^ Q' i / ((Q' i).factorial : ℂ)) hd]
    have hprod : (∏ i ∈ D.erase d, (pair i) ^ Q' i / ((Q' i).factorial : ℂ)) =
        ∏ i ∈ D.erase d, (pair i) ^ Q i / ((Q i).factorial : ℂ) :=
      Finset.prod_congr rfl hrest
    rw [hprod]
    have hQ'd : Q' d = Q d + 1 := by
      simp only [Q', Finsupp.add_apply, Finsupp.single_eq_same]
    rw [hQ'd]
    have hfac : ((Q d + 1).factorial : ℂ) = ((Q d + 1 : ℕ) : ℂ) * ((Q d).factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h1 : ((Q d + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Q d)
    have h2 : ((Q d).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (Q d)
    rw [hfac, pow_succ]
    field_simp
  have hsum_add_one : ∀ (Q : ι →₀ ℕ) (d : ι),
      (Q + Finsupp.single d 1).sum (fun _ k => k) = Q.sum (fun _ k => k) + 1 := by
    intro Q d
    rw [Finsupp.sum_add_index' (by intro a; rfl) (by intro a b₁ b₂; rfl)]
    rw [Finsupp.sum_single_index (by rfl)]
  have hF_mul_V : ∀ r : ℕ,
      (∑ Q ∈ D.finsuppAntidiag r, evenProfileCoeff D pair Q • superMonomial x Q) *
          (∑ d ∈ D, pair d • x d) =
        ((r + 1 : ℕ) : ℂ) •
          ∑ R ∈ D.finsuppAntidiag (r + 1),
            evenProfileCoeff D pair R • superMonomial x R := by
    intro r
    let s : Finset ((ι →₀ ℕ) × ι) := D.finsuppAntidiag r ×ˢ D
    let t : Finset (ι →₀ ℕ) := D.finsuppAntidiag (r + 1)
    let g : (ι →₀ ℕ) × ι → (ι →₀ ℕ) := fun p => p.1 + Finsupp.single p.2 1
    let f : (ι →₀ ℕ) × ι → R := fun p =>
      (evenProfileCoeff D pair p.1 * pair p.2) • superMonomial x (g p)
    have hterm : ∀ p ∈ s, (evenProfileCoeff D pair p.1 • superMonomial x p.1) *
        (pair p.2 • x p.2) = f p := by
      intro p hp
      obtain ⟨hQ, hd⟩ := Finset.mem_product.mp hp
      have hQeven := hQeven_of_mem hQ
      calc
        (evenProfileCoeff D pair p.1 • superMonomial x p.1) * (pair p.2 • x p.2)
            = evenProfileCoeff D pair p.1 •
                (superMonomial x p.1 * (pair p.2 • x p.2)) := by
              rw [smul_mul_assoc]
        _ = evenProfileCoeff D pair p.1 • (pair p.2 •
              (superMonomial x p.1 * x p.2)) := by
              rw [mul_smul_comm]
        _ = (evenProfileCoeff D pair p.1 * pair p.2) •
              (superMonomial x p.1 * x p.2) := by
              rw [smul_smul]
        _ = (evenProfileCoeff D pair p.1 * pair p.2) • superMonomial x (g p) := by
              rw [hM_mul_single p.1 p.2 hQeven]
    have hmaps : ∀ p ∈ s, g p ∈ t := by
      intro p hp
      obtain ⟨hQ, hd⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_finsuppAntidiag'] at hQ ⊢
      constructor
      · rw [hsum_add_one, hQ.1]
      · intro i hi
        rw [Finsupp.mem_support_iff] at hi
        rw [Finsupp.add_apply] at hi
        by_cases hid : i = p.2
        · subst hid
          exact hd
        · rw [Finsupp.single_eq_of_ne hid, add_zero] at hi
          exact hQ.2 (Finsupp.mem_support_iff.mpr hi)
    have hfiber : ∀ R ∈ t,
        (∑ p ∈ s with g p = R, f p) =
          (((r + 1 : ℕ) : ℂ) * evenProfileCoeff D pair R) • superMonomial x R := by
      intro R hR
      let TR : Finset ι := D.filter fun d => 0 < R d
      have hRsum : R.sum (fun _ k => k) = r + 1 := (Finset.mem_finsuppAntidiag'.mp hR).1
      have hRsupp : R.support ⊆ D := (Finset.mem_finsuppAntidiag'.mp hR).2
      have hfiber_bij : (∑ p ∈ s with g p = R, f p) =
          ∑ d ∈ TR, ((R d : ℂ) * evenProfileCoeff D pair R) • superMonomial x R := by
        refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [s, Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨hQ, hd⟩, hg⟩ := hp
          refine Finset.mem_filter.mpr ⟨hd, ?_⟩
          have hpos : (g p) p.2 = p.1 p.2 + 1 := by
            simp only [g, Finsupp.add_apply, Finsupp.single_eq_same]
          rw [hg] at hpos
          omega
        · intro p hp p' hp' heq
          simp only [s, Finset.mem_filter, Finset.mem_product] at hp hp'
          obtain ⟨⟨hQ, hd⟩, hgp⟩ := hp
          obtain ⟨⟨hQ', hd'⟩, hgp'⟩ := hp'
          have h1 : p.1 + Finsupp.single p.2 1 = p'.1 + Finsupp.single p'.2 1 := by
            have hg12 : g p = g p' := by rw [hgp, hgp']
            simpa only [g] using hg12
          have h2 : p.1 = p'.1 := by
            rw [heq] at h1
            exact add_right_cancel h1
          exact Prod.ext h2 heq
        · intro d hd
          simp only [TR, Finset.mem_filter] at hd
          obtain ⟨hdD, hpos⟩ := hd
          let Q : ι →₀ ℕ := R - Finsupp.single d 1
          have hdne : R d ≠ 0 := by omega
          have hcancel : Q + Finsupp.single d 1 = R :=
            Finsupp.sub_add_single_one_cancel hdne
          have hQmem : Q ∈ D.finsuppAntidiag r := by
            rw [Finset.mem_finsuppAntidiag']
            constructor
            · have h1 := congrArg (fun u : ι →₀ ℕ => u.sum (fun _ k => k)) hcancel
              rw [hsum_add_one] at h1
              rw [hRsum] at h1
              omega
            · intro i hi
              rw [Finsupp.mem_support_iff] at hi
              refine hRsupp ?_
              rw [Finsupp.mem_support_iff]
              intro hRi0
              have hle : Q i ≤ R i := by
                rw [← hcancel, Finsupp.add_apply]
                omega
              rw [hRi0] at hle
              omega
          refine ⟨(Q, d), ?_, rfl⟩
          simp only [s, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hQmem, hdD⟩, hcancel⟩
        · intro p hp
          simp only [s, Finset.mem_filter, Finset.mem_product] at hp
          obtain ⟨⟨hQ, hd⟩, hg⟩ := hp
          have hcoeff := hcoeff_single p.1 p.2 hd
          have hRd : R p.2 = p.1 p.2 + 1 := by
            have h1 : (g p) p.2 = R p.2 := by rw [hg]
            simp only [g, Finsupp.add_apply, Finsupp.single_eq_same] at h1
            exact h1.symm
          have hcoeff' : evenProfileCoeff D pair p.1 * pair p.2 =
              (R p.2 : ℂ) * evenProfileCoeff D pair R := by
            rw [hcoeff, hRd, ← hg]
          simp only [f, g, hg, hcoeff']
      rw [hfiber_bij]
      have hsumscalar : (∑ d ∈ TR, (R d : ℂ)) = ((r + 1 : ℕ) : ℂ) := by
        have hTR : (∑ d ∈ TR, (R d : ℂ)) = ∑ d ∈ D, (R d : ℂ) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro d hd hnot
          simp only [TR, Finset.mem_filter] at hnot
          have h0 : R d = 0 := by
            by_contra hne
            exact hnot ⟨hd, Nat.pos_of_ne_zero hne⟩
          rw [h0]
          simp
        rw [hTR]
        have hD : (∑ d ∈ D, (R d : ℂ)) = ∑ d ∈ R.support, (R d : ℂ) := by
          refine (Finset.sum_subset hRsupp ?_).symm
          intro d hd hnot
          rw [Finsupp.notMem_support_iff.mp hnot]
          simp
        rw [hD]
        have hcast : (∑ d ∈ R.support, (R d : ℂ)) = ((R.sum (fun _ k => k) : ℕ) : ℂ) := by
          rw [Finsupp.sum, Nat.cast_sum]
        rw [hcast, hRsum]
      calc
        (∑ d ∈ TR, ((R d : ℂ) * evenProfileCoeff D pair R) • superMonomial x R)
            = (∑ d ∈ TR, (R d : ℂ)) • (evenProfileCoeff D pair R • superMonomial x R) := by
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [smul_smul]
        _ = (((r + 1 : ℕ) : ℂ) * evenProfileCoeff D pair R) • superMonomial x R := by
              rw [hsumscalar, smul_smul]
    calc
      (∑ Q ∈ D.finsuppAntidiag r, evenProfileCoeff D pair Q • superMonomial x Q) *
          (∑ d ∈ D, pair d • x d)
          = ∑ Q ∈ D.finsuppAntidiag r,
              ∑ d ∈ D, (evenProfileCoeff D pair Q • superMonomial x Q) *
                (pair d • x d) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ p ∈ s, f p := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun Q hQ => Finset.sum_congr rfl fun d hd => ?_
            exact hterm (Q, d) (Finset.mem_product.mpr ⟨hQ, hd⟩)
      _ = ∑ R ∈ t, ∑ p ∈ s with g p = R, f p := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
      _ = ∑ R ∈ t, (((r + 1 : ℕ) : ℂ) * evenProfileCoeff D pair R) •
              superMonomial x R := by
            refine Finset.sum_congr rfl fun R hR => hfiber R hR
      _ = ((r + 1 : ℕ) : ℂ) •
            ∑ R ∈ D.finsuppAntidiag (r + 1),
              evenProfileCoeff D pair R • superMonomial x R := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun R _ => ?_
            rw [smul_smul]
  have hpow : ∀ r : ℕ,
      (∑ d ∈ D, pair d • x d) ^ r =
        (r.factorial : ℂ) •
          ∑ Q ∈ D.finsuppAntidiag r, evenProfileCoeff D pair Q • superMonomial x Q := by
    intro r
    induction r with
    | zero =>
        simp [evenProfileCoeff, superMonomial_zero]
    | succ r ih =>
        rw [pow_succ, ih, smul_mul_assoc, hF_mul_V r, smul_smul]
        congr 1
        rw [mul_comm ((r.factorial : ℕ) : ℂ) ((r + 1 : ℕ) : ℂ), ← Nat.cast_mul,
          ← Nat.factorial_succ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_mul_assoc, hpow r]
  have hfac_ne : ((r.factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [smul_mul_assoc, superMonomial_mul θ x hx Q P,
    hcross_zero Q P (hQeven_of_mem hQ), pow_zero, one_smul, add_comm]

/-- The same word-series identity modulo an ideal: if `expV` has the truncated exponential of
`∑ d ∈ D, pair d • x d` as its limit in the ideal filtration, then for every `m` it agrees modulo
`F m` with a finite sum over profiles `Q` supported on `D` of factorial-weighted sorted monomials. -/
theorem exp_sub_truncExp_mul_superMonomial_mem
    {R : Type*} [Ring R] [Algebra ℂ R]
    {ι : Type*} [DecidableEq ι] [LinearOrder ι]
    (θ : ι → ℤ) (x : ι → R)
    (hx : ∀ i j, x i * x j = superSwapSign θ i j • (x j * x i))
    (D : Finset ι) (hDeven : ∀ d ∈ D, ¬ Odd (θ d))
    (pair : ι → ℂ) (P : ι →₀ ℕ)
    (F : ℕ → Ideal R) (hFside : ∀ m : ℕ, (F m).IsTwoSided) (expV : R)
    (hexpV : ∀ m : ℕ, ∃ n : ℕ,
      expV - ∑ r ∈ Finset.range (n + 1), ((r.factorial : ℂ)⁻¹) •
        (∑ d ∈ D, pair d • x d) ^ r ∈ F m)
    (m : ℕ) :
    ∃ n : ℕ,
      expV * superMonomial x P -
          ∑ r ∈ Finset.range (n + 1),
            ∑ Q ∈ D.finsuppAntidiag r,
              evenProfileCoeff D pair Q • superMonomial x (P + Q) ∈ F m := by
  obtain ⟨n, hn⟩ := hexpV m
  refine ⟨n, ?_⟩
  have hmul : (expV - ∑ r ∈ Finset.range (n + 1), ((r.factorial : ℂ)⁻¹) •
        (∑ d ∈ D, pair d • x d) ^ r) * superMonomial x P ∈ F m :=
    (hFside m).mul_mem_of_left (superMonomial x P) hn
  rw [sub_mul, truncExp_mul_superMonomial θ x hx D hDeven pair P n] at hmul
  exact hmul

end HodgeAtoms
