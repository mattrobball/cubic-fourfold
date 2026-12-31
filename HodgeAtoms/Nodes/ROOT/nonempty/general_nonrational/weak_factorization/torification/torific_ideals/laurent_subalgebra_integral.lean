module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

open LaurentPolynomial

/-- A field-subalgebra of the Laurent polynomial ring that contains an element with both a
negative and a positive exponent has `T` integral over it. -/
theorem isIntegral_T_of_both_signs {K : Type*} [Field K]
    (R : Subalgebra K (LaurentPolynomial K))
    {f : LaurentPolynomial K} (hf : f ∈ R)
    (hneg : ∃ n : ℤ, n < 0 ∧ f.coeff n ≠ 0)
    (hpos : ∃ n : ℤ, 0 < n ∧ f.coeff n ≠ 0) :
    IsIntegral R (T (1 : ℤ) : LaurentPolynomial K) := by
  classical
  obtain ⟨nNeg, hnNeg, hnNegNe⟩ := hneg
  obtain ⟨nPos, hnPos, hnPosNe⟩ := hpos
  let s : Finset ℤ := f.coeff.support
  have hs : s.Nonempty :=
    ⟨nNeg, (Finsupp.mem_support_iff).2 (by simpa [s] using hnNegNe)⟩
  let m : ℤ := s.min' hs
  let M : ℤ := s.max' hs
  have hm_mem : m ∈ s := Finset.min'_mem s hs
  have hM_mem : M ∈ s := Finset.max'_mem s hs
  have hnNeg_mem : nNeg ∈ s := (Finsupp.mem_support_iff).2 (by simpa [s] using hnNegNe)
  have hnPos_mem : nPos ∈ s := (Finsupp.mem_support_iff).2 (by simpa [s] using hnPosNe)
  have hm_lt : m < 0 := lt_of_le_of_lt (Finset.min'_le s nNeg hnNeg_mem) hnNeg
  have hM_pos : 0 < M := lt_of_lt_of_le hnPos (Finset.le_max' s nPos hnPos_mem)
  have hMm : m < M := hm_lt.trans hM_pos
  have hMm_pos : 0 < M - m := sub_pos.mpr hMm
  let degN : ℕ := (M - m).toNat
  have hdegZ : (degN : ℤ) = M - m := Int.toNat_of_nonneg hMm_pos.le
  let kN : ℕ := (-m).toNat
  have hk_nonneg : 0 ≤ -m := (neg_pos.mpr hm_lt).le
  have hkZ : (kN : ℤ) = -m := Int.toNat_of_nonneg hk_nonneg
  have hk_lt : kN < degN := by
    apply Int.ofNat_lt.mp
    rw [hkZ, hdegZ]
    have : -m < M + -m := lt_add_of_pos_left (-m) hM_pos
    simpa [sub_eq_add_neg] using this
  have haM : f.coeff M ≠ 0 := (Finsupp.mem_support_iff).1 (by simpa [s] using hM_mem)
  let a : K := (f.coeff M)⁻¹
  have ha_inv : a * f.coeff M = 1 := inv_mul_cancel₀ haM
  let c : R := ⟨a • f, R.smul_mem hf a⟩
  have hC : algebraMap R (LaurentPolynomial K) c = C a * f := by
    have hcval : algebraMap R (LaurentPolynomial K) c = a • f := rfl
    rw [hcval, Algebra.smul_def, C_eq_algebraMap]
  have hCscalar (t : K) :
      algebraMap R (LaurentPolynomial K) (algebraMap K R t) = C t := by
    rw [← IsScalarTower.algebraMap_apply K R (LaurentPolynomial K), C_eq_algebraMap]
  have hrepr :
      (T (degN : ℤ) : LaurentPolynomial K) =
        C a * f * T (-m) -
          ∑ i ∈ s.erase M, C (a * f.coeff i) * T (i - m) := by
    apply LaurentPolynomial.ext
    intro d
    rw [AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_sum, coeff_mul_T, coeff_C_mul,
      T_apply]
    have happ :
        ((∑ i ∈ s.erase M, (C (a * f.coeff i) * T (i - m)).coeff) : ℤ →₀ K) d =
          ∑ i ∈ s.erase M, (C (a * f.coeff i) * T (i - m)).coeff d :=
      Finsupp.finsetSum_apply (s.erase M)
        (fun i => (C (a * f.coeff i) * T (i - m)).coeff) d
    rw [happ]
    have hshift : d - -m = d + m := by ring
    rw [hshift]
    simp only [coeff_C_mul_T]
    have hsum :
        (∑ i ∈ s.erase M, if i - m = d then a * f.coeff i else 0) =
          if d + m ∈ s.erase M then a * f.coeff (d + m) else 0 := by
      have hcond : ∀ i, (i - m = d ↔ d + m = i) := by
        intro i
        rw [sub_eq_iff_eq_add, eq_comm]
      simp_rw [hcond]
      exact Finset.sum_ite_eq (s.erase M) (d + m) (fun i => a * f.coeff i)
    rw [hsum]
    by_cases hd : (degN : ℤ) = d
    · have hd' : d + m = M := by
        rw [← hd, hdegZ]
        ring
      simp [hd, hd', ha_inv]
    · have hne : d + m ≠ M := by
        intro hdm
        apply hd
        have hdsub : d = (d + m) - m := by ring
        rw [hdsub, hdm, hdegZ]
      by_cases hmem : d + m ∈ s.erase M
      · simp [hd, hmem]
      · have hcoeff0 : f.coeff (d + m) = 0 := by
          have hnot : d + m ∉ s := by
            intro hdmem
            exact hmem (Finset.mem_erase.mpr ⟨hne, hdmem⟩)
          exact (Finsupp.notMem_support_iff).1 (by simpa [s] using hnot)
        simp [hd, hmem, hcoeff0]
  let p : Polynomial R :=
    Polynomial.X ^ degN - Polynomial.C c * Polynomial.X ^ kN +
      ∑ i ∈ s.erase M,
        Polynomial.C (algebraMap K R (a * f.coeff i)) * Polynomial.X ^ (i - m).toNat
  have hcoeff_high : ∀ j : ℕ, degN < j → p.coeff j = 0 := by
    intro j hj
    have hk_ne : kN ≠ j := by
      intro hk
      exact (lt_of_lt_of_le hk_lt hj.le).ne hk
    have hi_ne (i : ℤ) (hi : i ∈ s.erase M) : (i - m).toNat ≠ j := by
      intro hij
      have hi_mem : i ∈ s := Finset.mem_of_mem_erase hi
      have hi_ge : m ≤ i := Finset.min'_le s i hi_mem
      have hi_lt : i < M := lt_of_le_of_ne (Finset.le_max' s i hi_mem) (Finset.ne_of_mem_erase hi)
      have hjZ : ((i - m).toNat : ℤ) = i - m := Int.toNat_of_nonneg (sub_nonneg.mpr hi_ge)
      have hlt : (i - m).toNat < degN := by
        apply Int.ofNat_lt.mp
        rw [hjZ, hdegZ]
        exact sub_lt_sub_right hi_lt m
      exact (lt_of_lt_of_le hlt hj.le).ne hij
    unfold p
    rw [Polynomial.coeff_add, Polynomial.coeff_sub]
    have hX : ((Polynomial.X ^ degN : Polynomial R)).coeff j = 0 := by
      rw [Polynomial.coeff_X_pow, if_neg hj.ne.symm]
    have hCk : (Polynomial.C c * Polynomial.X ^ kN).coeff j = 0 := by
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk_ne.symm]
    have hS :
        (∑ i ∈ s.erase M,
            Polynomial.C (algebraMap K R (a * f.coeff i)) * Polynomial.X ^ (i - m).toNat).coeff j =
          0 := by
      have hdist (t : Finset ℤ) :
          (∑ i ∈ t,
              Polynomial.C (algebraMap K R (a * f.coeff i)) *
                Polynomial.X ^ (i - m).toNat).coeff j =
            ∑ i ∈ t,
              (Polynomial.C (algebraMap K R (a * f.coeff i)) *
                Polynomial.X ^ (i - m).toNat).coeff j := by
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro b t hb ih
          rw [Finset.sum_insert hb, Finset.sum_insert hb, Polynomial.coeff_add, ih]
      rw [hdist]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (hi_ne i hi).symm, mul_zero]
    rw [hX, hCk, hS]
    simp
  have hcoeff_deg : p.coeff degN = 1 := by
    have hk_ne : kN ≠ degN := hk_lt.ne
    have hi_ne (i : ℤ) (hi : i ∈ s.erase M) : (i - m).toNat ≠ degN := by
      intro hij
      have hi_mem : i ∈ s := Finset.mem_of_mem_erase hi
      have hi_ge : m ≤ i := Finset.min'_le s i hi_mem
      have hi_lt : i < M := lt_of_le_of_ne (Finset.le_max' s i hi_mem) (Finset.ne_of_mem_erase hi)
      have hjZ : ((i - m).toNat : ℤ) = i - m := Int.toNat_of_nonneg (sub_nonneg.mpr hi_ge)
      have hlt : (i - m).toNat < degN := by
        apply Int.ofNat_lt.mp
        rw [hjZ, hdegZ]
        exact sub_lt_sub_right hi_lt m
      exact hlt.ne hij
    unfold p
    rw [Polynomial.coeff_add, Polynomial.coeff_sub]
    have hX : ((Polynomial.X ^ degN : Polynomial R)).coeff degN = 1 := by
      simp [Polynomial.coeff_X_pow]
    have hCk : (Polynomial.C c * Polynomial.X ^ kN).coeff degN = 0 := by
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk_ne.symm]
    have hS :
        (∑ i ∈ s.erase M,
            Polynomial.C (algebraMap K R (a * f.coeff i)) * Polynomial.X ^ (i - m).toNat).coeff
          degN = 0 := by
      have hdist (t : Finset ℤ) :
          (∑ i ∈ t,
              Polynomial.C (algebraMap K R (a * f.coeff i)) *
                Polynomial.X ^ (i - m).toNat).coeff degN =
            ∑ i ∈ t,
              (Polynomial.C (algebraMap K R (a * f.coeff i)) *
                Polynomial.X ^ (i - m).toNat).coeff degN := by
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro b t hb ih
          rw [Finset.sum_insert hb, Finset.sum_insert hb, Polynomial.coeff_add, ih]
      rw [hdist]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (hi_ne i hi).symm, mul_zero]
    rw [hX, hCk, hS]
    simp
  have hle : p.natDegree ≤ degN :=
    (Polynomial.natDegree_le_iff_coeff_eq_zero).2 hcoeff_high
  have hge : degN ≤ p.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (p := p) (n := degN) (by simp [hcoeff_deg])
  have hnd : p.natDegree = degN := le_antisymm hle hge
  have hpMonic : p.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnd, hcoeff_deg]
  have hpow_deg : (T (1 : ℤ) : LaurentPolynomial K) ^ degN = T (degN : ℤ) := by
    rw [T_pow]
    simp
  have hpow_k : (T (1 : ℤ) : LaurentPolynomial K) ^ kN = T (-m) := by
    rw [T_pow, hkZ]
    simp
  have hEval : Polynomial.aeval (T (1 : ℤ) : LaurentPolynomial K) p = 0 := by
    let x : LaurentPolynomial K := T (1 : ℤ)
    have hpow_i (i : ℤ) (hi : i ∈ s.erase M) :
        x ^ (i - m).toNat = T (i - m) := by
      have hi_mem : i ∈ s := Finset.mem_of_mem_erase hi
      have hi_ge : m ≤ i := Finset.min'_le s i hi_mem
      rw [T_pow, Int.toNat_of_nonneg (sub_nonneg.mpr hi_ge)]
      simp
    calc
      Polynomial.aeval x p =
          x ^ degN - algebraMap R (LaurentPolynomial K) c * x ^ kN +
            ∑ i ∈ s.erase M,
              algebraMap R (LaurentPolynomial K) (algebraMap K R (a * f.coeff i)) *
                x ^ (i - m).toNat := by
        simp only [p, map_add, map_sub, map_sum, map_mul, Polynomial.aeval_X_pow,
          Polynomial.aeval_C]
      _ = T (degN : ℤ) - C a * f * T (-m) +
            ∑ i ∈ s.erase M, C (a * f.coeff i) * T (i - m) := by
        rw [hpow_deg, hpow_k, hC]
        refine congrArg (fun t => T (degN : ℤ) - C a * f * T (-m) + t) ?_
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hCscalar, hpow_i i hi]
      _ = 0 := by
        rw [hrepr]
        ring
  exact ⟨p, hpMonic, hEval⟩

/-- A `K`-subalgebra of `K[T, T⁻¹]` contained in neither polynomial half — the Laurent
polynomials with no negative exponents, and those with no positive exponents — is a base over
which the whole Laurent polynomial ring is integral. -/
@[blueprint "laurent_subalgebra_integral"]
theorem laurent_subalgebra_integral {K : Type*} [Field K]
    (R : Subalgebra K (LaurentPolynomial K))
    (hneg : ¬ (R : Set (LaurentPolynomial K)) ⊆ {f | ∀ n : ℤ, n < 0 → f.coeff n = 0})
    (hpos : ¬ (R : Set (LaurentPolynomial K)) ⊆ {f | ∀ n : ℤ, 0 < n → f.coeff n = 0}) :
    Algebra.IsIntegral R (LaurentPolynomial K) := by
  classical
  have hexists :
      ∃ f : LaurentPolynomial K, f ∈ R ∧
        (∃ n : ℤ, n < 0 ∧ f.coeff n ≠ 0) ∧ (∃ n : ℤ, 0 < n ∧ f.coeff n ≠ 0) := by
    obtain ⟨f, hf, hfnot⟩ := Set.not_subset.mp hneg
    obtain ⟨g, hg, hgnot⟩ := Set.not_subset.mp hpos
    simp only [Set.mem_ofPred_eq] at hfnot hgnot
    have hfneg : ∃ n : ℤ, n < 0 ∧ f.coeff n ≠ 0 := by
      by_contra h
      apply hfnot
      intro n hn
      by_contra hnz
      exact h ⟨n, hn, hnz⟩
    have hgpos : ∃ n : ℤ, 0 < n ∧ g.coeff n ≠ 0 := by
      by_contra h
      apply hgnot
      intro n hn
      by_contra hnz
      exact h ⟨n, hn, hnz⟩
    obtain ⟨n, hn, hfn⟩ := hfneg
    obtain ⟨p, hp, hgp⟩ := hgpos
    by_cases hfpos : ∃ q : ℤ, 0 < q ∧ f.coeff q ≠ 0
    · exact ⟨f, hf, ⟨n, hn, hfn⟩, hfpos⟩
    · by_cases hgneg : ∃ q : ℤ, q < 0 ∧ g.coeff q ≠ 0
      · exact ⟨g, hg, hgneg, ⟨p, hp, hgp⟩⟩
      · refine ⟨f + g, R.add_mem hf hg, ?_, ?_⟩
        · refine ⟨n, hn, ?_⟩
          have hgn : g.coeff n = 0 := by
            by_contra hnz
            exact hgneg ⟨n, hn, hnz⟩
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hgn, add_zero]
          exact hfn
        · refine ⟨p, hp, ?_⟩
          have hfp : f.coeff p = 0 := by
            by_contra hnz
            exact hfpos ⟨p, hp, hnz⟩
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hfp, zero_add]
          exact hgp
  obtain ⟨f, hf, hfneg, hfpos⟩ := hexists
  have hT : IsIntegral R (T (1 : ℤ) : LaurentPolynomial K) :=
    isIntegral_T_of_both_signs R hf hfneg hfpos
  have hTinv : IsIntegral R (T (-1 : ℤ) : LaurentPolynomial K) := by
    let e : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K := invert
    let S : Subalgebra K (LaurentPolynomial K) := R.map e.toAlgHom
    have hfS : e f ∈ S := Subalgebra.mem_map.2 ⟨f, hf, rfl⟩
    have hSneg : ∃ n : ℤ, n < 0 ∧ (e f).coeff n ≠ 0 := by
      obtain ⟨q, hq, hfq⟩ := hfpos
      refine ⟨-q, neg_lt_zero.mpr hq, ?_⟩
      simpa [e, invert_apply] using hfq
    have hSpos : ∃ n : ℤ, 0 < n ∧ (e f).coeff n ≠ 0 := by
      obtain ⟨q, hq, hfq⟩ := hfneg
      refine ⟨-q, neg_pos.mpr hq, ?_⟩
      simpa [e, invert_apply] using hfq
    have hIntS : IsIntegral S (T (1 : ℤ) : LaurentPolynomial K) :=
      isIntegral_T_of_both_signs S hfS hSneg hSpos
    obtain ⟨q, hq, hq0⟩ := hIntS
    let ψ : R ≃ₐ[K] S := Subalgebra.equivMapOfInjective R e.toAlgHom e.injective
    let φ : S →+* R := ψ.symm.toRingHom
    let q' : Polynomial R := q.map φ
    have hq' : q'.Monic := hq.map φ
    have hTsym : e.symm (T (1 : ℤ) : LaurentPolynomial K) = T (-1 : ℤ) := by
      apply (Equiv.symm_apply_eq (e : LaurentPolynomial K ≃ LaurentPolynomial K)).mpr
      simp [e]
    have hφ (s : S) :
        algebraMap R (LaurentPolynomial K) (φ s) =
          e.symm (algebraMap S (LaurentPolynomial K) s) := by
      have hcoe :
          (s : LaurentPolynomial K) = e ((ψ.symm s : R) : LaurentPolynomial K) := by
        simpa [ψ] using
          (Subalgebra.coe_equivMapOfInjective_apply (S := R) (f := e.toAlgHom)
            (hf := e.injective) (ψ.symm s))
      have hval : ((ψ.symm s : R) : LaurentPolynomial K) = e.symm (s : LaurentPolynomial K) := by
        apply_fun e using e.injective
        simpa using hcoe.symm
      simpa [φ] using hval
    refine ⟨q', hq', ?_⟩
    rw [show q' = q.map φ from rfl, Polynomial.eval₂_map]
    have hhom : (algebraMap R (LaurentPolynomial K)).comp φ =
        e.symm.toRingHom.comp (algebraMap S (LaurentPolynomial K)) := by
      apply RingHom.ext
      intro s
      exact hφ s
    rw [hhom, ← hTsym]
    calc Polynomial.eval₂ (e.symm.toRingHom.comp (algebraMap S (LaurentPolynomial K)))
          (e.symm (T (1 : ℤ))) q
        = e.symm.toRingHom
            (Polynomial.eval₂ (algebraMap S (LaurentPolynomial K)) (T (1 : ℤ)) q) :=
          (Polynomial.hom_eval₂ q (algebraMap S (LaurentPolynomial K)) e.symm.toRingHom
            (T (1 : ℤ))).symm
      _ = 0 := by
          rw [hq0]
          exact map_zero _
  rw [Algebra.isIntegral_iff]
  intro x
  have hmonomial (i : ℤ) : IsIntegral R (C (x.coeff i) * T i) := by
    rw [C_eq_algebraMap, IsScalarTower.algebraMap_apply K R (LaurentPolynomial K)]
    refine IsIntegral.mul isIntegral_algebraMap ?_
    obtain hle | hlt := le_or_gt 0 i
    · rw [show T i = (T (1 : ℤ) : LaurentPolynomial K) ^ i.toNat by
        rw [T_pow]
        congr 1
        rw [Int.toNat_of_nonneg hle]
        ring]
      exact IsIntegral.pow hT i.toNat
    · rw [show T i = (T (-1 : ℤ) : LaurentPolynomial K) ^ (-i).toNat by
        rw [T_pow]
        congr 1
        rw [Int.toNat_of_nonneg (neg_nonneg.mpr hlt.le)]
        ring]
      exact IsIntegral.pow hTinv (-i).toNat
  have hx : x = ∑ i ∈ x.coeff.support, C (x.coeff i) * T i := by
    apply LaurentPolynomial.ext
    intro d
    rw [AddMonoidAlgebra.coeff_sum]
    have happ :
        ((∑ i ∈ x.coeff.support, (C (x.coeff i) * T i).coeff) : ℤ →₀ K) d =
          ∑ i ∈ x.coeff.support, (C (x.coeff i) * T i).coeff d :=
      Finsupp.finsetSum_apply x.coeff.support (fun i => (C (x.coeff i) * T i).coeff) d
    rw [happ]
    simp_rw [coeff_C_mul_T]
    have hcond : ∀ i, (i = d ↔ d = i) := fun _ => eq_comm
    simp_rw [hcond]
    rw [Finset.sum_ite_eq]
    by_cases hd : d ∈ x.coeff.support
    · rw [if_pos hd]
    · rw [if_neg hd]
      exact (Finsupp.notMem_support_iff).1 hd
  rw [hx]
  refine Finset.induction_on x.coeff.support ?_ ?_
  · simp
    exact isIntegral_zero
  · intro i t hi ht
    rw [Finset.sum_insert hi]
    exact IsIntegral.add (hmonomial i) ht

end HodgeAtoms
