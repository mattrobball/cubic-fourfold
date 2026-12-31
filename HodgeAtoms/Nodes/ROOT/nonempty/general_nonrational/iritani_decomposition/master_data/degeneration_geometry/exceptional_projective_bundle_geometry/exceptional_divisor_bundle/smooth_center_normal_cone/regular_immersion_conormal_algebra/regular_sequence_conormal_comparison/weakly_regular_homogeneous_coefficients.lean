module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-- Let `A` be any commutative ring, `r : ℕ`, and `s : Fin r → A`, with the list `List.ofFn s`
weakly regular (successive multiplication is injective modulo each preceding sequence). Put
`I = Ideal.span (Set.range s)`. For every `n`, every homogeneous `F : MvPolynomial (Fin r) A` of
total degree `n`, and every exponent vector `d`, membership of `F.eval s` in `I^(n+1)` implies
`F.coeff d ∈ I`. The statement includes `r = 0`, the zero ring, and `I = ⊤`, with no Noetherian
or local hypothesis. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_sequence_conormal_comparison.weakly_regular_homogeneous_coefficients"]
theorem HodgeAtoms.weakly_regular_homogeneous_coefficients {A : Type*} [CommRing A]
    (r : ℕ) (s : Fin r → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn s))
    (n : ℕ) (F : MvPolynomial (Fin r) A) (hF : F.IsHomogeneous n)
    (d : Fin r →₀ ℕ)
    (hmem : F.eval s ∈ (Ideal.span (Set.range s)) ^ (n + 1)) :
    F.coeff d ∈ Ideal.span (Set.range s) := by
  classical
  have hcoeff : ∀ {r n : ℕ} (J : Ideal A) (F : MvPolynomial (Fin r) A),
      F.IsHomogeneous n → (∀ d, F.coeff d ∈ J) →
      F ∈ J • MvPolynomial.homogeneousSubmodule (Fin r) A n := by
    intro r n J F hF hc
    rw [F.as_sum]
    apply Submodule.sum_mem
    intro d hd
    have hdeg : d.degree = n := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hF (MvPolynomial.mem_support_iff.mp hd)
    have hm : MvPolynomial.monomial d (1 : A) ∈
        MvPolynomial.homogeneousSubmodule (Fin r) A n :=
      MvPolynomial.isHomogeneous_monomial (1 : A) hdeg
    simpa only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] using
      (Submodule.smul_mem_smul (hc d) hm)
  have hmap : ∀ {r : ℕ} (s : Fin r → A) (n : ℕ),
      Submodule.map (MvPolynomial.aeval s).toLinearMap
        ((Ideal.span (Set.range s)) • MvPolynomial.homogeneousSubmodule (Fin r) A n) =
      (Ideal.span (Set.range s)) ^ (n + 1) := by
    intro r s n
    rw [Submodule.map_smul'', ← Ideal.span_pow_eq_map_homogeneousSubmodule,
      smul_eq_mul, pow_succ']
  have hraise : ∀ {r n : ℕ} (s : Fin r → A) (F : MvPolynomial (Fin r) A),
      F.IsHomogeneous n → (∀ d, F.coeff d ∈ Ideal.span (Set.range s)) →
      F.eval s ∈ (Ideal.span (Set.range s)) ^ (n + 1) := by
    intro r n s F hF hc
    rw [← hmap s n]
    exact ⟨F, hcoeff _ F hF hc, rfl⟩
  have hrep : ∀ {r : ℕ} (s : Fin r → A) (n : ℕ) (y : A),
      y ∈ (Ideal.span (Set.range s)) ^ (n + 1) →
      ∃ F : MvPolynomial (Fin r) A, F.IsHomogeneous n ∧ F.eval s = y ∧
        ∀ d, F.coeff d ∈ Ideal.span (Set.range s) := by
    intro r s n y hy
    rw [← hmap s n] at hy
    obtain ⟨F, hF, hFy⟩ := hy
    refine ⟨F, ?_, hFy, ?_⟩
    · exact (Submodule.smul_le.mpr (fun a _ P hP =>
        (MvPolynomial.homogeneousSubmodule (Fin r) A n).smul_mem a hP)) hF
    · have hle : (Ideal.span (Set.range s)) • MvPolynomial.homogeneousSubmodule (Fin r) A n ≤
          MvPolynomial.coeffsIn (Fin r) (Ideal.span (Set.range s)) := by
        apply Submodule.smul_le.mpr
        intro a ha P _ d
        simpa only [MvPolynomial.coeff_smul, smul_eq_mul] using
          (Ideal.span (Set.range s)).mul_mem_right (P.coeff d) ha
      exact hle hF
  have hrel : ∀ {r : ℕ} (t : Fin r → A) (f : A) (K : Ideal A),
      Ideal.span (Set.range t) ≤ K → f ∈ K →
      IsSMulRegular (A ⧸ Ideal.span (Set.range t)) f →
      (∀ (n : ℕ) (F : MvPolynomial (Fin r) A), F.IsHomogeneous n →
        F.eval t ∈ (Ideal.span (Set.range t)) ^ (n + 1) →
        ∀ d, F.coeff d ∈ Ideal.span (Set.range t)) →
      ∀ (n l : ℕ), l ≤ n → ∀ p : Polynomial (MvPolynomial (Fin r) A),
        (∀ i, i ≤ n → (p.coeff i).IsHomogeneous (n - i)) →
        (∀ i, l < i → p.coeff i = 0) → p.eval₂ (MvPolynomial.eval t) f = 0 →
        ∀ i d, (p.coeff i).coeff d ∈ K := by
    intro r t f K hJK hfK hf hprev n l
    induction l with
    | zero =>
      intro _ p hhom hbound hzero i d
      by_cases hi : i = 0
      · subst i
        have hp : p = Polynomial.C (p.coeff 0) := by
          apply Polynomial.ext
          intro j
          by_cases hj : j = 0
          · simp [hj]
          · simp [Polynomial.coeff_C, hj, hbound j (Nat.pos_of_ne_zero hj)]
        have he : (p.coeff 0).eval t = 0 := by
          have hz := hzero
          conv at hz => lhs; rw [hp]
          simpa only [Polynomial.eval₂_C] using hz
        apply hJK
        apply hprev n (p.coeff 0) (by simpa using hhom 0 (Nat.zero_le n))
        simp [he]
      · simp [hbound i (Nat.pos_of_ne_zero hi)]
    | succ l ih =>
      intro hln p hhom hbound hzero
      let J := Ideal.span (Set.range t)
      have hdeg : p.natDegree < l + 2 := by
        exact Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hbound)
      have he : (∑ i ∈ Finset.range (l + 2), (p.coeff i).eval t * f ^ i) = 0 := by
        simpa only [Polynomial.eval₂_eq_sum_range' (MvPolynomial.eval t) hdeg f] using hzero
      rw [show l + 2 = (l + 1) + 1 by omega, Finset.sum_range_succ] at he
      have hsum : (∑ i ∈ Finset.range (l + 1), (p.coeff i).eval t * f ^ i) ∈ J ^ (n - l) := by
        apply Ideal.sum_mem
        intro i hi
        have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
        have hpi : (p.coeff i).eval t ∈ J ^ (n - i) :=
          (Ideal.mem_span_pow_iff_exists_isHomogeneous t _).mpr
            ⟨p.coeff i, hhom i hin, rfl⟩
        exact (J ^ (n - l)).mul_mem_right (f ^ i)
          (Ideal.pow_le_pow_right (by have := Finset.mem_range.mp hi; omega) hpi)
      have htop : f ^ (l + 1) * (p.coeff (l + 1)).eval t ∈ J ^ (n - l) := by
        have ht : f ^ (l + 1) * (p.coeff (l + 1)).eval t =
            -(∑ i ∈ Finset.range (l + 1), (p.coeff i).eval t * f ^ i) := by
          linear_combination he
        rw [ht]
        exact (J ^ (n - l)).neg_mem hsum
      have hc : ∀ d, (p.coeff (l + 1)).coeff d ∈ J := by
        intro d
        have hP := hprev (n - (l + 1))
          (MvPolynomial.C (f ^ (l + 1)) * p.coeff (l + 1))
          ((hhom (l + 1) hln).C_mul (f ^ (l + 1)))
        have ht : (MvPolynomial.C (f ^ (l + 1)) * p.coeff (l + 1)).eval t ∈
            J ^ (n - (l + 1) + 1) := by
          simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_C,
            show n - (l + 1) + 1 = n - l by omega] using htop
        have hcd := hP ht d
        apply mem_of_isSMulRegular_quotient_of_smul_mem (hf.pow (l + 1))
        simpa only [MvPolynomial.coeff_C_mul, smul_eq_mul] using hcd
      have hev : (p.coeff (l + 1)).eval t ∈ J ^ (n - l) := by
        simpa only [show n - (l + 1) + 1 = n - l by omega] using
          hraise t (p.coeff (l + 1)) (hhom (l + 1) hln) hc
      obtain ⟨Q, hQ, hQeval⟩ :=
        (Ideal.mem_span_pow_iff_exists_isHomogeneous t _).mp hev
      let p' := p - Polynomial.monomial (l + 1) (p.coeff (l + 1)) +
        Polynomial.monomial l (MvPolynomial.C f * Q)
      have hbound' : ∀ i, l < i → p'.coeff i = 0 := by
        intro i hi
        by_cases hit : i = l + 1
        · simp [p', hit, Polynomial.coeff_monomial]
        · simp [p', Polynomial.coeff_monomial, Ne.symm hit,
            hbound i (by omega), show l ≠ i by omega]
      have hhom' : ∀ i, i ≤ n → (p'.coeff i).IsHomogeneous (n - i) := by
        intro i hin
        by_cases hit : i = l + 1
        · simpa [hbound' i (by omega)] using MvPolynomial.isHomogeneous_zero (Fin r) A (n - i)
        by_cases hil : i = l
        · subst i
          simpa [p', Polynomial.coeff_monomial] using (hhom l (by omega)).add (hQ.C_mul f)
        · simpa [p', Polynomial.coeff_monomial, hit, Ne.symm hit, hil, Ne.symm hil] using hhom i hin
      have heval' : p'.eval₂ (MvPolynomial.eval t) f = 0 := by
        simp only [p', Polynomial.eval₂_add, Polynomial.eval₂_sub,
          Polynomial.eval₂_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_C]
        rw [hzero, hQeval, pow_succ]
        ring
      have hh := ih (by omega) p' hhom' hbound' heval'
      intro i d
      by_cases hit : i = l + 1
      · subst i
        exact hJK (hc d)
      by_cases hil : i = l
      · subst i
        have hadd : (p.coeff l).coeff d + f * Q.coeff d ∈ K := by
          simpa [p', Polynomial.coeff_monomial, MvPolynomial.coeff_C_mul] using hh l d
        have hmul := K.mul_mem_right (Q.coeff d) hfK
        simpa using K.sub_mem hadd hmul
      · simpa [p', Polynomial.coeff_monomial, hit, Ne.symm hit, hil, Ne.symm hil] using hh i d
  have hqr : ∀ (r : ℕ) (s : Fin r → A),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn s) →
      ∀ (n : ℕ) (F : MvPolynomial (Fin r) A), F.IsHomogeneous n →
        F.eval s ∈ (Ideal.span (Set.range s)) ^ (n + 1) →
        ∀ d, F.coeff d ∈ Ideal.span (Set.range s) := by
    intro r
    induction r with
    | zero =>
      intro s _ n F _ hF d
      have hJ : Ideal.span (Set.range s) = ⊥ := by simp [Set.range_eq_empty]
      have he : F.eval s = 0 := by simpa [hJ] using hF
      have hC : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
      have hc : F.coeff 0 = 0 := by
        have hz := he
        conv at hz => lhs; rw [hC]
        simpa only [MvPolynomial.eval_C] using hz
      have hz : F = 0 := by rw [hC, hc, map_zero]
      simp [hz]
    | succ r ih =>
      intro s hreg n F hF hmem
      let t : Fin r → A := fun i => s i.castSucc
      let f := s (Fin.last r)
      let J := Ideal.span (Set.range t)
      let K := Ideal.span (Set.range s)
      have hlist : List.ofFn s = List.ofFn t ++ [f] := by
        simpa only [List.concat_eq_append] using List.ofFn_succ' s
      have hJ : Ideal.ofList (List.ofFn t) = J := by
        simp [Ideal.ofList, J, Set.range, List.mem_ofFn]
      have hh := (RingTheory.Sequence.isWeaklyRegular_append_iff A
        (List.ofFn t) [f]).mp (hlist ▸ hreg)
      have hf : IsSMulRegular (A ⧸ J) f := by
        have hf0 := (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ f).mp hh.2
        have htop : (Ideal.ofList (List.ofFn t) • (⊤ : Submodule A A)) = J := by
          change (Ideal.ofList (List.ofFn t) * ⊤ : Ideal A) = J
          rw [hJ, Ideal.mul_top]
        rw [htop] at hf0
        exact hf0
      have hJK : J ≤ K := by
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨i.castSucc, rfl⟩
      have hfK : f ∈ K := Ideal.subset_span ⟨Fin.last r, rfl⟩
      have hzrel : ∀ P : MvPolynomial (Fin (r + 1)) A,
          P.IsHomogeneous n → P.eval s = 0 → ∀ d, P.coeff d ∈ K := by
        intro P hP hPe
        let q := finSuccEquiv' (Fin.last r)
        let G := MvPolynomial.rename q P
        let p := MvPolynomial.optionEquivLeft A (Fin r) G
        have hG : G.IsHomogeneous n := hP.rename_isHomogeneous
        have hGp : ((MvPolynomial.optionEquivLeft A (Fin r)).symm p).IsHomogeneous n := by
          simpa only [p, AlgEquiv.symm_apply_apply] using hG
        have hhom : ∀ i, i ≤ n → (p.coeff i).IsHomogeneous (n - i) := by
          intro i hin
          exact hGp.coeff_isHomogeneous_of_optionEquivLeft_symm i (n - i) (by omega)
        have hdeg : p.natDegree ≤ n := by
          by_cases hz : G = 0
          · simp [p, hz]
          · dsimp only [p]
            rw [MvPolynomial.natDegree_optionEquivLeft]
            exact (MvPolynomial.degreeOf_le_totalDegree G none).trans (le_of_eq (hG.totalDegree hz))
        have heval : p.eval₂ (MvPolynomial.eval t) f = P.eval s := by
          rw [Polynomial.eval₂_eq_eval_map, ← MvPolynomial.optionEquivLeft_elim_eval]
          dsimp only [G]
          rw [MvPolynomial.eval_rename]
          congr 2
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [q, f]
          · intro j
            simp [q, t, finSuccEquiv'_last_apply_castSucc]
        have hpc := hrel t f K hJK hfK hf (ih t hh.1) n n le_rfl p hhom
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hdeg) (heval.trans hPe)
        intro d
        let d' := d.mapDomain q
        have hd := hpc (d' none) d'.some
        rw [MvPolynomial.optionEquivLeft_coeff_some_coeff_none] at hd
        simpa only [G, d', MvPolynomial.coeff_rename_mapDomain q q.injective] using hd
      obtain ⟨Q, hQ, hQeval, hQc⟩ := hrep s n (F.eval s) hmem
      have hdiff : (F - Q).eval s = 0 := by rw [map_sub, hQeval, sub_self]
      have hc := hzrel (F - Q) (hF.sub hQ) hdiff
      intro d
      have hh := K.add_mem (hc d) (hQc d)
      simpa only [MvPolynomial.coeff_sub, sub_add_cancel] using hh
  exact hqr r s hreg n F hF hmem d
