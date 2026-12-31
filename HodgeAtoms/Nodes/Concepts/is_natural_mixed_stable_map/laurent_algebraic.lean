module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open LaurentPolynomial Polynomial

namespace HodgeAtoms

/-- A Laurent polynomial over a field that satisfies a nonzero polynomial relation with
coefficients in the base field is constant. -/
theorem laurent_eq_C_of_eval_eq_zero {L : Type*} [Field L]
    (q : LaurentPolynomial L) (f : Polynomial L) (hf : f ≠ 0)
    (heval : Polynomial.eval₂ LaurentPolynomial.C q f = 0) :
    ∃ c : L, q = LaurentPolynomial.C c := by
  have pow_le : ∀ (p : LaurentPolynomial L) (M : ℤ), (∀ n ∈ p.coeff.support, n ≤ M) →
      ∀ k : ℕ, (∀ n ∈ (p ^ k).coeff.support, n ≤ k * M) ∧ (p ^ k).coeff (k * M) = (p.coeff M) ^ k := by
    intro p M hM k
    induction k with
    | zero =>
      constructor
      · intro n hn
        rw [pow_zero, Finsupp.mem_support_iff, LaurentPolynomial.coeff_one] at hn
        have : n = 0 := by by_contra hne; simp [hne] at hn
        subst this; simp
      · simp [pow_zero]
    | succ k ih =>
      rw [pow_succ]
      have hcoeff : ∀ n : ℤ, (p ^ k * p).coeff n =
          ∑ x ∈ (p ^ k).coeff.support ×ˢ p.coeff.support with x.1 + x.2 = n,
            (p ^ k).coeff x.1 * p.coeff x.2 := fun n => by
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.sum]
      constructor
      · intro n hn
        have hne : (p ^ k * p).coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
        rw [hcoeff n] at hne
        obtain ⟨⟨a, b⟩, hab, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        have ha := ih.1 a hab.1.1
        have hb := hM b hab.1.2
        rw [← hab.2, Nat.cast_succ, add_mul, one_mul]
        linarith
      · rw [hcoeff]
        have huniq : ((p ^ k).coeff.support ×ˢ p.coeff.support).filter
            (fun x => x.1 + x.2 = ↑(k + 1) * M) ⊆ {(↑k * M, M)} := by
          intro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Prod.mk.injEq] at hab ⊢
          have ha := ih.1 a hab.1.1
          have hb := hM b hab.1.2
          rw [Nat.cast_succ, add_mul, one_mul] at hab
          constructor <;> linarith
        by_cases hmem : ((↑k * M, M) : ℤ × ℤ) ∈
            ((p ^ k).coeff.support ×ˢ p.coeff.support).filter (fun x => x.1 + x.2 = ↑(k + 1) * M)
        · have hset : ((p ^ k).coeff.support ×ˢ p.coeff.support).filter
              (fun x => x.1 + x.2 = ↑(k + 1) * M) = {(↑k * M, M)} :=
            Finset.Subset.antisymm huniq (Finset.singleton_subset_iff.mpr hmem)
          rw [hset, Finset.sum_singleton, ih.2, pow_succ]
        · have hemp : ((p ^ k).coeff.support ×ˢ p.coeff.support).filter
              (fun x => x.1 + x.2 = ↑(k + 1) * M) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have := Finset.mem_singleton.mp (huniq hx)
            exact hmem (this ▸ hx)
          rw [hemp, Finset.sum_empty]
          simp only [Finset.mem_filter, Finset.mem_product, Nat.cast_succ, add_mul, one_mul,
            and_true, not_and] at hmem
          by_cases hpM : p.coeff M = 0
          · rw [hpM, zero_pow (Nat.succ_ne_zero k)]
          · have h1 : (↑k * M) ∈ (p ^ k).coeff.support := by
              rw [Finsupp.mem_support_iff, ih.2]
              exact pow_ne_zero k hpM
            have h2 : M ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hpM
            exact absurd h2 (hmem h1)
  have ne_zero_of_pos_max : ∀ (p : LaurentPolynomial L) (M : ℤ), 0 < M → M ∈ p.coeff.support →
      (∀ n ∈ p.coeff.support, n ≤ M) → Polynomial.eval₂ LaurentPolynomial.C p f ≠ 0 := by
    intro p M hMpos hMmem hMmax hev
    have hcoeff := congrArg (fun r : LaurentPolynomial L => r.coeff (f.natDegree * M)) hev
    rw [Polynomial.eval₂_eq_sum_range] at hcoeff
    change _ = 0 at hcoeff
    have hsum : (∑ i ∈ Finset.range (f.natDegree + 1),
        LaurentPolynomial.C (f.coeff i) * p ^ i).coeff (f.natDegree * M) =
        f.coeff f.natDegree * (p.coeff M) ^ f.natDegree := by
      rw [AddMonoidAlgebra.coeff_sum]
      change Finsupp.applyAddHom (f.natDegree * M)
        (∑ i ∈ Finset.range (f.natDegree + 1), (LaurentPolynomial.C (f.coeff i) * p ^ i).coeff) = _
      rw [map_sum, Finset.sum_eq_single f.natDegree]
      · change (LaurentPolynomial.C (f.coeff f.natDegree) * p ^ f.natDegree).coeff
          (f.natDegree * M) = _
        rw [LaurentPolynomial.coeff_C_mul, (pow_le p M hMmax f.natDegree).2]
      · intro i hi hne
        have hilt : i < f.natDegree :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
        change (LaurentPolynomial.C (f.coeff i) * p ^ i).coeff (f.natDegree * M) = 0
        rw [LaurentPolynomial.coeff_C_mul]
        have hnot : (f.natDegree : ℤ) * M ∉ (p ^ i).coeff.support := by
          intro hmem
          have hle := (pow_le p M hMmax i).1 _ hmem
          have hlt : (i : ℤ) * M < (f.natDegree : ℤ) * M :=
            mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hilt) hMpos
          linarith
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    have hzero : f.coeff f.natDegree * (p.coeff M) ^ f.natDegree = 0 := hsum.symm.trans hcoeff
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (pow_ne_zero f.natDegree (Finsupp.mem_support_iff.mp hMmem)) hzero
  refine ⟨q.coeff 0, ?_⟩
  ext n
  have hC : (LaurentPolynomial.C (q.coeff 0)).coeff n = if 0 = n then q.coeff 0 else 0 := by
    simpa [LaurentPolynomial.T_zero] using LaurentPolynomial.coeff_C_mul_T (q.coeff 0) 0 n
  rw [hC]
  split_ifs with hn
  · subst hn; rfl
  · have hn' : n ≠ 0 := Ne.symm hn
    by_contra hne
    have hmem : n ∈ q.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hnonempty : q.coeff.support.Nonempty := ⟨n, hmem⟩
    rcases lt_or_gt_of_ne hn' with hneg | hpos
    · have hne' : -n ∈ (LaurentPolynomial.invert q).coeff.support := by
        rw [Finsupp.mem_support_iff, LaurentPolynomial.invert_apply, neg_neg]
        exact hne
      have hMpos : 0 < (LaurentPolynomial.invert q).coeff.support.max' ⟨-n, hne'⟩ :=
        lt_of_lt_of_le (neg_pos.mpr hneg) (Finset.le_max' _ _ hne')
      have heval' : Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.invert q) f = 0 := by
        have hcomp : LaurentPolynomial.invert (Polynomial.eval₂ LaurentPolynomial.C q f) =
            Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.invert q) f := by
          change ((LaurentPolynomial.invert (R := L)).toRingHom)
              (Polynomial.eval₂ LaurentPolynomial.C q f) = _
          rw [Polynomial.hom_eval₂]
          congr 1
          exact RingHom.ext fun a => LaurentPolynomial.invert_C a
        rw [← hcomp, heval, map_zero]
      exact ne_zero_of_pos_max (LaurentPolynomial.invert q) _ hMpos (Finset.max'_mem _ _)
        (fun k hk => Finset.le_max' _ k hk) heval'
    · have hMpos : 0 < q.coeff.support.max' hnonempty :=
        lt_of_lt_of_le hpos (Finset.le_max' _ _ hmem)
      exact ne_zero_of_pos_max q _ hMpos (Finset.max'_mem _ _)
        (fun k hk => Finset.le_max' _ k hk) heval

end HodgeAtoms
