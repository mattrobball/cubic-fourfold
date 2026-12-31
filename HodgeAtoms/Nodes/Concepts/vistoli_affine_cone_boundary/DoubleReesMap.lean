module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

open scoped TensorProduct

namespace HodgeAtoms
namespace doubleExtRees

universe v

variable {R : Type v} [CommRing R]

open Classical in
/-- Membership-carrying version of the class map to the associated graded ring. -/
noncomputable def mkOfMem (I : Ideal R) (n : ℕ) (x : R) : I.AssociatedGraded :=
  if h : x ∈ I ^ n then Ideal.AssociatedGraded.mk I n ⟨x, h⟩ else 0

private lemma mkOfMem_of_mem_aux {I : Ideal R} {n : ℕ} {x : R} (hx : x ∈ I ^ n) :
    mkOfMem I n x = Ideal.AssociatedGraded.mk I n ⟨x, hx⟩ := by
  simp [mkOfMem, hx]

lemma mkOfMem_of_mem {I : Ideal R} {n : ℕ} {x : R} (hx : x ∈ I ^ n) :
    mkOfMem I n x = Ideal.AssociatedGraded.mk I n ⟨x, hx⟩ :=
  mkOfMem_of_mem_aux hx

private lemma mkOfMem_eq_zero_of_mem_pow {I : Ideal R} {n : ℕ} {x : R}
    (hx : x ∈ I ^ (n + 1)) : mkOfMem I n x = 0 := by
  have hx' : x ∈ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hx
  rw [mkOfMem_of_mem hx']
  exact (Ideal.AssociatedGraded.mk_eq_zero_iff
    (I := I) (n := n) ⟨x, hx'⟩).mpr hx

private lemma mkOfMem_zero {I : Ideal R} (n : ℕ) : mkOfMem I n 0 = 0 := by
  have h0 : (0 : R) ∈ I ^ n := zero_mem _
  rw [mkOfMem_of_mem h0]
  exact map_zero (Ideal.AssociatedGraded.mk I n)

private lemma mkOfMem_add {I : Ideal R} {n : ℕ} {x y : R}
    (hx : x ∈ I ^ n) (hy : y ∈ I ^ n) :
    mkOfMem I n (x + y) = mkOfMem I n x + mkOfMem I n y := by
  have hxy : x + y ∈ I ^ n := add_mem hx hy
  rw [mkOfMem_of_mem hx, mkOfMem_of_mem hy, mkOfMem_of_mem hxy]
  simpa using map_add (Ideal.AssociatedGraded.mk I n)
    (⟨x, hx⟩ : ↥(I ^ n)) ⟨y, hy⟩

private lemma mkOfMem_smul {I : Ideal R} {n : ℕ} (r : R) {x : R}
    (hx : x ∈ I ^ n) : mkOfMem I n (r * x) = r • mkOfMem I n x := by
  have hrx : r * x ∈ I ^ n := Ideal.mul_mem_left (I ^ n) r hx
  rw [mkOfMem_of_mem hx, mkOfMem_of_mem hrx]
  simpa [smul_eq_mul] using (map_smul (Ideal.AssociatedGraded.mk I n) r
    (⟨x, hx⟩ : ↥(I ^ n)))

private lemma mkOfMem_mk_zero_aux {I : Ideal R} (r : R) :
    mkOfMem I 0 r = algebraMap R I.AssociatedGraded r := by
  have h : r ∈ I ^ 0 := by simp
  rw [mkOfMem_of_mem h]
  simpa using (Ideal.AssociatedGraded.mk_zero (I := I) ⟨r, h⟩)

lemma mkOfMem_mk_zero {I : Ideal R} (r : R) :
    mkOfMem I 0 r = algebraMap R I.AssociatedGraded r :=
  mkOfMem_mk_zero_aux r

private lemma mkOfMem_one_zero_aux {I : Ideal R} : mkOfMem I 0 1 = 1 := by
  rw [mkOfMem_mk_zero, map_one]

lemma mkOfMem_one_zero {I : Ideal R} : mkOfMem I 0 1 = 1 :=
  mkOfMem_one_zero_aux

lemma mk_mem_map_pow_of_mem_mul {I J : Ideal R} {n b : ℕ} {x : R}
    (hx : x ∈ I ^ n * J ^ b) :
    mkOfMem J b x ∈
      (I.map (algebraMap R J.AssociatedGraded)) ^ n := by
  let A := I.map (algebraMap R J.AssociatedGraded)
  have hC : x ∈ J ^ b ∧ mkOfMem J b x ∈ A ^ n := by
    refine Submodule.mul_induction_on (M := I ^ n) (N := J ^ b) hx ?_ ?_
    · intro r hr y hy
      have hrJ : r * y ∈ J ^ b := Ideal.mul_mem_left (J ^ b) r hy
      refine ⟨hrJ, ?_⟩
      rw [mkOfMem_of_mem hrJ]
      have hrmem : algebraMap R J.AssociatedGraded r ∈ A ^ n := by
        change algebraMap R J.AssociatedGraded r ∈
          (Ideal.map (algebraMap R J.AssociatedGraded) I) ^ n
        have hpow := Ideal.map_pow (algebraMap R J.AssociatedGraded) I n
        rw [← hpow]
        exact Ideal.mem_map_of_mem
          (algebraMap R J.AssociatedGraded : R →+* J.AssociatedGraded) hr
      have h0 : Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩ =
          algebraMap R J.AssociatedGraded r :=
        Ideal.AssociatedGraded.mk_zero (I := J) ⟨r, J.mem_pow_zero r⟩
      have hmul := Ideal.AssociatedGraded.mk_mul_mk (I := J) (m := 0) (n := b)
        ⟨r, J.mem_pow_zero r⟩ ⟨y, hy⟩
      have hmul' : Ideal.AssociatedGraded.mk J 0 ⟨r, J.mem_pow_zero r⟩ *
          Ideal.AssociatedGraded.mk J b ⟨y, hy⟩ =
            Ideal.AssociatedGraded.mk J b ⟨r * y, hrJ⟩ := by
        rw [hmul]
        exact Ideal.AssociatedGraded.mk_congr (Nat.zero_add b) _
      rw [h0] at hmul'
      have heq : Ideal.AssociatedGraded.mk J b ⟨r * y, hrJ⟩ =
          algebraMap R J.AssociatedGraded r * Ideal.AssociatedGraded.mk J b ⟨y, hy⟩ :=
        hmul'.symm
      rw [heq]
      have hAtwo : A.IsTwoSided :=
        Ideal.instIsTwoSided (α := J.AssociatedGraded) A
      have htwo : (A ^ n).IsTwoSided := Ideal.IsTwoSided.instHPowNat n
      exact htwo.mul_mem_of_left (Ideal.AssociatedGraded.mk J b ⟨y, hy⟩) hrmem
    · intro u v hu hv
      have huvJ : u + v ∈ J ^ b := add_mem hu.1 hv.1
      refine ⟨huvJ, ?_⟩
      rw [mkOfMem_of_mem huvJ]
      have hu' : Ideal.AssociatedGraded.mk J b ⟨u, hu.1⟩ ∈ A ^ n := by
        simpa [mkOfMem_of_mem hu.1] using hu.2
      have hv' : Ideal.AssociatedGraded.mk J b ⟨v, hv.1⟩ ∈ A ^ n := by
        simpa [mkOfMem_of_mem hv.1] using hv.2
      have hsum : Ideal.AssociatedGraded.mk J b ⟨u + v, huvJ⟩ =
          Ideal.AssociatedGraded.mk J b ⟨u, hu.1⟩ +
            Ideal.AssociatedGraded.mk J b ⟨v, hv.1⟩ := by
        simpa using map_add (Ideal.AssociatedGraded.mk J b)
          (⟨u, hu.1⟩ : ↥(J ^ b)) ⟨v, hv.1⟩
      rw [hsum]
      exact add_mem hu' hv'
  exact hC.2

/-- The linear-map building block at one monomial. -/
noncomputable def term (J : Ideal R) (p : ℤ × ℤ) (c : R) :
    LaurentPolynomial J.AssociatedGraded :=
  if 0 ≤ p.2 then
    AddMonoidAlgebra.single p.1 (mkOfMem J p.2.toNat c)
  else 0

private lemma term_zero_aux (J : Ideal R) (p : ℤ × ℤ) : term J p 0 = 0 := by
  unfold term
  by_cases hp : 0 ≤ p.2
  · simp [hp, mkOfMem_zero]
  · simp [hp]

lemma term_zero (J : Ideal R) (p : ℤ × ℤ) : term J p 0 = 0 := term_zero_aux J p

private lemma term_of_nonneg_aux (J : Ideal R) (p : ℤ × ℤ) (hp : 0 ≤ p.2) (c : R) :
    term J p c = AddMonoidAlgebra.single p.1 (mkOfMem J p.2.toNat c) := by
  unfold term
  simp [hp]

lemma term_of_nonneg (J : Ideal R) (p : ℤ × ℤ) (hp : 0 ≤ p.2) (c : R) :
    term J p c = AddMonoidAlgebra.single p.1 (mkOfMem J p.2.toNat c) :=
  term_of_nonneg_aux J p hp c

private lemma term_coeff (J : Ideal R) (p : ℤ × ℤ) (c : R) (a : ℤ) :
    (term J p c).coeff a =
      if p.1 = a ∧ 0 ≤ p.2 then
        mkOfMem J p.2.toNat c
      else 0 := by
  unfold term
  by_cases hp : 0 ≤ p.2
  · simp only [hp, if_true]
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hpa : p.1 = a
    · subst hpa
      simp [hp]
    · have hne : a ≠ p.1 := fun h => hpa h.symm
      simp [Finsupp.single_apply, hne, hpa, hp]
  · simp [hp]

private lemma term_add (J : Ideal R) (p : ℤ × ℤ) {x y : R}
    (hx : x ∈ J ^ p.2.toNat) (hy : y ∈ J ^ p.2.toNat) :
    term J p (x + y) = term J p x + term J p y := by
  unfold term
  by_cases hp : 0 ≤ p.2
  · simp only [hp, if_true]
    rw [mkOfMem_add hx hy, AddMonoidAlgebra.single_add]
  · simp [hp]

private lemma term_smul (J : Ideal R) (p : ℤ × ℤ) (r : R) {c : R}
    (hc : c ∈ J ^ p.2.toNat) :
    term J p (r * c) = r • term J p c := by
  unfold term
  by_cases hp : 0 ≤ p.2
  · simp only [hp, if_true]
    rw [mkOfMem_smul r hc, AddMonoidAlgebra.smul_single]
  · simp [hp]

private lemma term_mul_nonneg (J : Ideal R) (p q : ℤ × ℤ) {c d : R}
    (hc : c ∈ J ^ p.2.toNat) (hd : d ∈ J ^ q.2.toNat)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) :
    term J (p + q) (c * d) = term J p c * term J q d := by
  unfold term
  have hpq : 0 ≤ (p + q).2 := by
    simp only [Prod.snd_add]
    exact add_nonneg hp hq
  simp only [hp, hq, hpq, if_true]
  rw [AddMonoidAlgebra.single_mul_single]
  congr 1
  have hdeg : (p + q).2.toNat = p.2.toNat + q.2.toNat := by
    simpa using Int.toNat_add hp hq
  have hcd : c * d ∈ J ^ (p.2.toNat + q.2.toNat) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hc hd
  rw [hdeg, mkOfMem_of_mem hcd, mkOfMem_of_mem hc, mkOfMem_of_mem hd]
  exact (Ideal.AssociatedGraded.mk_mul_mk (I := J) (m := p.2.toNat)
    (n := q.2.toNat) ⟨c, hc⟩ ⟨d, hd⟩).symm

private lemma term_mul_one_neg (J : Ideal R) (p q : ℤ × ℤ) {c d : R}
    (hc : c ∈ J ^ p.2.toNat) (hd : d ∈ J ^ q.2.toNat)
    (hp : 0 ≤ p.2) (hq : q.2 < 0) :
    term J (p + q) (c * d) = term J p c * term J q d := by
  unfold term
  have hq' : ¬ 0 ≤ q.2 := by omega
  simp only [hp, hq', if_true, if_false, mul_zero]
  by_cases hpq : 0 ≤ (p + q).2
  · simp only [hpq, if_true]
    have hn : (p + q).2.toNat + 1 ≤ p.2.toNat := by
      have hle : ((p + q).2.toNat : ℤ) + 1 ≤ (p.2.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hpq, Int.toNat_of_nonneg hp]
        have hpqval : (p + q).2 = p.2 + q.2 := rfl
        rw [hpqval]
        omega
      exact_mod_cast hle
    have hcdmem : c * d ∈ J ^ p.2.toNat := by
      have hclosed := Ideal.mul_mem_left (J ^ p.2.toNat) d hc
      simpa [mul_comm] using hclosed
    have hmem : c * d ∈ J ^ ((p + q).2.toNat + 1) :=
      Ideal.pow_le_pow_right hn hcdmem
    rw [mkOfMem_eq_zero_of_mem_pow hmem]
    simp
  · rw [if_neg hpq]

private lemma term_mul_neg_nonneg (J : Ideal R) (p q : ℤ × ℤ) {c d : R}
    (hc : c ∈ J ^ p.2.toNat) (hd : d ∈ J ^ q.2.toNat)
    (hp : p.2 < 0) (hq : 0 ≤ q.2) :
    term J (p + q) (c * d) = term J p c * term J q d := by
  unfold term
  have hp' : ¬ 0 ≤ p.2 := by omega
  simp only [hp', hq, if_false, if_true, zero_mul]
  by_cases hpq : 0 ≤ (p + q).2
  · simp only [hpq, if_true]
    have hn : (p + q).2.toNat + 1 ≤ q.2.toNat := by
      have hle : ((p + q).2.toNat : ℤ) + 1 ≤ (q.2.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hpq, Int.toNat_of_nonneg hq]
        have hpqval : (p + q).2 = p.2 + q.2 := rfl
        rw [hpqval]
        omega
      exact_mod_cast hle
    have hcdmem : c * d ∈ J ^ q.2.toNat := Ideal.mul_mem_left (J ^ q.2.toNat) c hd
    have hmem : c * d ∈ J ^ ((p + q).2.toNat + 1) :=
      Ideal.pow_le_pow_right hn hcdmem
    rw [mkOfMem_eq_zero_of_mem_pow hmem]
    simp
  · rw [if_neg hpq]

private lemma term_mul (J : Ideal R) (p q : ℤ × ℤ) {c d : R}
    (hc : c ∈ J ^ p.2.toNat) (hd : d ∈ J ^ q.2.toNat) :
    term J (p + q) (c * d) = term J p c * term J q d := by
  by_cases hp : 0 ≤ p.2
  · by_cases hq : 0 ≤ q.2
    · exact term_mul_nonneg J p q hc hd hp hq
    · exact term_mul_one_neg J p q hc hd hp (by omega)
  · have hpneg : p.2 < 0 := by omega
    by_cases hq : 0 ≤ q.2
    · exact term_mul_neg_nonneg J p q hc hd hpneg hq
    · have hsumneg : ¬ 0 ≤ (p + q).2 := by
        simp only [Prod.snd_add]
        omega
      unfold term
      simp only [hp, hq, hsumneg, if_false, mul_zero]

/-- The coefficient map `B(I, J) → G_J[T; T⁻¹]` at `f` by forgetting negative
`J`-degree terms after passing to `G_J`. -/
noncomputable def phiFun (I J : Ideal R) (f : doubleExtRees I J) :
    LaurentPolynomial J.AssociatedGraded :=
  ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
    term J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p)

private lemma phiFun_zero (I J : Ideal R) : phiFun I J 0 = 0 := by
  unfold phiFun
  simp

private lemma phi_coeff (I J : Ideal R) (f : doubleExtRees I J) (a : ℤ) :
    (phiFun I J f).coeff a =
      ∑ p ∈ (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support.filter
          (fun p => p.1 = a ∧ 0 ≤ p.2)),
        mkOfMem J p.2.toNat
          (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) := by
  classical
  unfold phiFun
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => term_coeff J p _ a

private lemma phiFun_add (I J : Ideal R) (f g : doubleExtRees I J) :
    phiFun I J (f + g) = phiFun I J f + phiFun I J g := by
  classical
  let F : ℤ × ℤ →₀ R := ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff
  let G : ℤ × ℤ →₀ R := ((g : AddMonoidAlgebra R (ℤ × ℤ))).coeff
  let s : Finset (ℤ × ℤ) := F.support ∪ G.support
  have hF_s : F.support ⊆ s := Finset.subset_union_left
  have hG_s : G.support ⊆ s := Finset.subset_union_right
  have hFG_coeff : ∀ p : ℤ × ℤ,
      ((f + g : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)).coeff p =
        F p + G p := by
    intro p
    have hfg : ((f + g : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
        (f : AddMonoidAlgebra R (ℤ × ℤ)) + (g : AddMonoidAlgebra R (ℤ × ℤ)) := rfl
    rw [hfg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hFG_s : ((f + g : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)).coeff.support ⊆ s := by
    intro p hp
    rw [Finsupp.mem_support_iff] at hp
    rw [hFG_coeff p] at hp
    by_cases hF0 : F p = 0
    · have hG0 : G p ≠ 0 := by
        intro hG0
        exact hp (by rw [hF0, hG0, add_zero])
      exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hG0)
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hF0)
  have hphi_f : phiFun I J f = ∑ p ∈ s, term J p (F p) := by
    unfold phiFun
    refine Finset.sum_subset hF_s fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp]
    exact term_zero J p
  have hphi_g : phiFun I J g = ∑ p ∈ s, term J p (G p) := by
    unfold phiFun
    refine Finset.sum_subset hG_s fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp]
    exact term_zero J p
  have hphi_fg : phiFun I J (f + g) =
      ∑ p ∈ s, term J p (((f + g : doubleExtRees I J) :
        AddMonoidAlgebra R (ℤ × ℤ)).coeff p) := by
    unfold phiFun
    refine Finset.sum_subset hFG_s fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp]
    exact term_zero J p
  calc
    phiFun I J (f + g)
        = ∑ p ∈ s, term J p (((f + g : doubleExtRees I J) :
            AddMonoidAlgebra R (ℤ × ℤ)).coeff p) := hphi_fg
    _ = ∑ p ∈ s, (term J p (F p) + term J p (G p)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hFG_coeff p]
          exact term_add J p
            (Ideal.mul_le_right (coeff_mem I J f p))
            (Ideal.mul_le_right (coeff_mem I J g p))
    _ = (∑ p ∈ s, term J p (F p)) + (∑ p ∈ s, term J p (G p)) :=
          Finset.sum_add_distrib
    _ = phiFun I J f + phiFun I J g := by rw [hphi_f, hphi_g]

private lemma phiFun_smul (I J : Ideal R) (r : R) (f : doubleExtRees I J) :
    phiFun I J (r • f) = r • phiFun I J f := by
  classical
  let F : ℤ × ℤ →₀ R := ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff
  let s : Finset (ℤ × ℤ) := F.support
  have hr_coeff : ∀ p : ℤ × ℤ,
      ((r • f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)).coeff p =
        r * F p := by
    intro p
    have hsmul : ((r • f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
        r • (f : AddMonoidAlgebra R (ℤ × ℤ)) := rfl
    rw [hsmul, Algebra.smul_def]
    have hmap : algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) r =
        AddMonoidAlgebra.single (0 : ℤ × ℤ) r := by
      simpa using congrFun (AddMonoidAlgebra.coe_algebraMap (R := R) (A := R)
        (M := ℤ × ℤ)) r
    rw [hmap, AddMonoidAlgebra.coeff_single_mul_apply]
    simp [F]
  have hrf_s : ((r • f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)).coeff.support ⊆ s := by
    intro p hp
    rw [Finsupp.mem_support_iff] at hp
    rw [hr_coeff p] at hp
    exact Finsupp.mem_support_iff.mpr (fun hF0 => hp (by rw [hF0, mul_zero]))
  have hphi_rf : phiFun I J (r • f) =
      ∑ p ∈ s, term J p (r * F p) := by
    unfold phiFun
    refine Finset.sum_subset hrf_s fun p _ hp => ?_
    rw [Finsupp.notMem_support_iff.mp hp]
    exact term_zero J p
  have hphi_f : phiFun I J f = ∑ p ∈ s, term J p (F p) := by
    unfold phiFun
    rfl
  calc
    phiFun I J (r • f)
        = ∑ p ∈ s, term J p (r * F p) := hphi_rf
    _ = ∑ p ∈ s, r • term J p (F p) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact term_smul J p r (Ideal.mul_le_right (coeff_mem I J f p))
    _ = r • ∑ p ∈ s, term J p (F p) := (Finset.smul_sum).symm
    _ = r • phiFun I J f := by rw [hphi_f]

/-- The `R`-linear coefficient map to `G_J[T; T⁻¹]`. -/
noncomputable def phiLinear (I J : Ideal R) :
    doubleExtRees I J →ₗ[R] LaurentPolynomial J.AssociatedGraded where
  toFun := phiFun I J
  map_add' := phiFun_add I J
  map_smul' := phiFun_smul I J

private lemma phi_coeff_apply (I J : Ideal R) (f : doubleExtRees I J) (a : ℤ) :
    ((phiLinear I J) f).coeff a = (phiFun I J f).coeff a := rfl

private lemma phiLinear_apply (I J : Ideal R) (f : doubleExtRees I J) :
    (phiLinear I J) f = phiFun I J f := rfl

private lemma phiFun_mem (I J : Ideal R) (f : doubleExtRees I J) :
    phiFun I J f ∈ (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra := by
  rw [Ideal.mem_extendedReesAlgebra_iff_forall_natCast]
  intro n
  rw [phi_coeff I J f (n : ℤ)]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp1 : p.1 = (n : ℤ) := (Finset.mem_filter.mp hp).2.1
  have hmem : ((f : AddMonoidAlgebra R (ℤ × ℤ)).coeff p) ∈ I ^ n * J ^ p.2.toNat := by
    simpa [hp1] using coeff_mem I J f p
  exact mk_mem_map_pow_of_mem_mul hmem

private lemma phiFun_of_val_single (I J : Ideal R) {f : doubleExtRees I J}
    {p : ℤ × ℤ} {c : R}
    (hf : (f : AddMonoidAlgebra R (ℤ × ℤ)) = AddMonoidAlgebra.single p c) :
    phiFun I J f = term J p c := by
  classical
  unfold phiFun
  rw [hf]
  by_cases hc0 : c = 0
  · subst c
    simp [term_zero]
  · have hsupp : (AddMonoidAlgebra.single p c).coeff.support = {p} := by
      ext q
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hc0, eq_comm]
    rw [hsupp, Finset.sum_singleton]
    rw [AddMonoidAlgebra.coeff_single]
    simp

private lemma phiFun_mono_aux (I J : Ideal R) (p : ℤ × ℤ) (c : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat) :
    phiFun I J (mono I J p c hc) = term J p c := by
  exact phiFun_of_val_single I J (mono_val I J p c hc)

lemma phiFun_mono (I J : Ideal R) (p : ℤ × ℤ) (c : R)
    (hc : c ∈ I ^ p.1.toNat * J ^ p.2.toNat) :
    phiFun I J (mono I J p c hc) = term J p c :=
  phiFun_mono_aux I J p c hc

private lemma as_sum_mono (I J : Ideal R) (f : doubleExtRees I J) :
    f = ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
      mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (coeff_mem I J f p) := by
  apply Subtype.ext
  have hsum : (f : AddMonoidAlgebra R (ℤ × ℤ)) =
      ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
        AddMonoidAlgebra.single p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) := by
    have h := (AddMonoidAlgebra.sum_coeff_single
      (f : AddMonoidAlgebra R (ℤ × ℤ))).symm
    simpa [Finsupp.sum] using h
  have hcoe : ((∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
      mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (coeff_mem I J f p)) :
        doubleExtRees I J) =
      ∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
        AddMonoidAlgebra.single p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) := by
    change (doubleExtRees I J).val (∑ p ∈ ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support,
      mono I J p (((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p) (coeff_mem I J f p)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun p hp => mono_val I J p _ _
  exact hsum.trans hcoe.symm

private lemma phiFun_one (I J : Ideal R) : phiFun I J 1 = 1 := by
  classical
  have hval : ((1 : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : R) := by
    change (1 : AddMonoidAlgebra R (ℤ × ℤ)) =
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) 1
    rw [AddMonoidAlgebra.one_def]
    rfl
  rw [phiFun_of_val_single I J hval]
  unfold term
  simp only [le_refl, if_true, Int.toNat_zero]
  rw [mkOfMem_one_zero]
  rfl

private lemma phiFun_sum_mono (I J : Ideal R) {ι : Type*} (s : Finset ι)
    (p : ι → ℤ × ℤ) (c : ι → R)
    (hc : ∀ i, c i ∈ I ^ (p i).1.toNat * J ^ (p i).2.toNat) :
    (phiLinear I J) (∑ i ∈ s, mono I J (p i) (c i) (hc i)) =
      ∑ i ∈ s, term J (p i) (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using map_zero (phiLinear I J)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change phiFun I J (mono I J (p a) (c a) (hc a) +
        ∑ i ∈ s, mono I J (p i) (c i) (hc i)) =
          term J (p a) (c a) + ∑ i ∈ s, term J (p i) (c i)
      have ih' : phiFun I J (∑ i ∈ s, mono I J (p i) (c i) (hc i)) =
          ∑ i ∈ s, term J (p i) (c i) := by
        rw [← phiLinear_apply]
        exact ih
      rw [phiFun_add, ih', phiFun_mono]

private lemma phiFun_mul (I J : Ideal R) (f g : doubleExtRees I J) :
    phiFun I J (f * g) = phiFun I J f * phiFun I J g := by
  classical
  let sf := ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support
  let sg := ((g : AddMonoidAlgebra R (ℤ × ℤ))).coeff.support
  let cf := fun p : ℤ × ℤ => ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff p
  let cg := fun q : ℤ × ℤ => ((g : AddMonoidAlgebra R (ℤ × ℤ))).coeff q
  have hf := as_sum_mono I J f
  have hg := as_sum_mono I J g
  have hL : phiFun I J (f * g) =
      ∑ p ∈ sf, ∑ q ∈ sg, term J (p + q) (cf p * cg q) := by
    rw [hf, hg]
    have hprod : (∑ p ∈ sf, mono I J p (cf p) (coeff_mem I J f p)) *
        (∑ q ∈ sg, mono I J q (cg q) (coeff_mem I J g q)) =
        ∑ p ∈ sf, ∑ q ∈ sg, mono I J (p + q) (cf p * cg q)
          (mono_mem_mul I J (coeff_mem I J f p) (coeff_mem I J g q)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      refine Finset.sum_congr rfl fun q hq => ?_
      exact mono_mul I J p q (cf p) (cg q) (coeff_mem I J f p) (coeff_mem I J g q)
    rw [hprod]
    change (phiLinear I J) (∑ p ∈ sf, ∑ q ∈ sg,
        mono I J (p + q) (cf p * cg q)
          (mono_mem_mul I J (coeff_mem I J f p) (coeff_mem I J g q))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q hq => phiFun_mono I J (p + q) (cf p * cg q) _
  have hR : phiFun I J f * phiFun I J g =
      ∑ p ∈ sf, ∑ q ∈ sg, term J p (cf p) * term J q (cg q) := by
    rw [hf, hg]
    change (phiLinear I J) (∑ p ∈ sf, mono I J p (cf p) (coeff_mem I J f p)) *
        (phiLinear I J) (∑ q ∈ sg, mono I J q (cg q) (coeff_mem I J g q)) = _
    rw [phiFun_sum_mono I J sf (fun p => p) cf (fun p => coeff_mem I J f p),
      phiFun_sum_mono I J sg (fun q => q) cg (fun q => coeff_mem I J g q)]
    rw [Finset.sum_mul_sum]
  calc
    phiFun I J (f * g)
        = ∑ p ∈ sf, ∑ q ∈ sg, term J (p + q) (cf p * cg q) := hL
    _ = ∑ p ∈ sf, ∑ q ∈ sg, term J p (cf p) * term J q (cg q) := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          exact term_mul J p q
            (Ideal.mul_le_right (coeff_mem I J f p))
            (Ideal.mul_le_right (coeff_mem I J g q))
    _ = phiFun I J f * phiFun I J g := hR.symm

private lemma phi_mul_target (I J : Ideal R) (f g : doubleExtRees I J) :
    (⟨phiFun I J (f * g), phiFun_mem I J (f * g)⟩ :
        (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) =
      ⟨phiFun I J f, phiFun_mem I J f⟩ * ⟨phiFun I J g, phiFun_mem I J g⟩ := by
  apply Subtype.ext
  exact phiFun_mul I J f g

private noncomputable def phiTargetLinear (I J : Ideal R) :
    doubleExtRees I J →ₗ[R]
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra where
  toFun f := ⟨phiFun I J f, phiFun_mem I J f⟩
  map_add' f g := by
    apply Subtype.ext
    change phiFun I J (f + g) = phiFun I J f + phiFun I J g
    exact phiFun_add I J f g
  map_smul' r f := by
    apply Subtype.ext
    change phiFun I J (r • f) = r • phiFun I J f
    exact phiFun_smul I J r f

/-- The surjection `B(I, J) → (I G_J)[t; t⁻¹]` sending `s` to `t` and
`t` to the parameter. -/
noncomputable def toRightExtRees (I J : Ideal R) :
    doubleExtRees I J →ₐ[R]
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra :=
  AlgHom.ofLinearMap (phiTargetLinear I J)
    (by
      apply Subtype.ext
      change phiFun I J 1 = 1
      exact phiFun_one I J)
    (phi_mul_target I J)

@[simp]
lemma toRightExtRees_v (I J : Ideal R) :
    toRightExtRees I J (v I J) = 0 := by
  apply Subtype.ext
  change phiFun I J (v I J) = 0
  rw [phiFun_of_val_single I J (f := v I J) (p := ((0 : ℤ), (-1 : ℤ))) (c := 1)
    (by simpa using v_val I J)]
  unfold term
  simp

@[simp]
lemma toRightExtRees_u (I J : Ideal R) :
    toRightExtRees I J (u I J) =
      Ideal.extendedReesAlgebra.tInv (I.map (algebraMap R J.AssociatedGraded)) := by
  apply Subtype.ext
  change phiFun I J (u I J) =
    ((Ideal.extendedReesAlgebra.tInv (I.map (algebraMap R J.AssociatedGraded)) :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) :
        LaurentPolynomial J.AssociatedGraded)
  rw [Ideal.extendedReesAlgebra.coe_tInv]
  rw [phiFun_of_val_single I J (f := u I J) (p := ((-1 : ℤ), (0 : ℤ))) (c := 1)
    (by simpa using u_val I J)]
  unfold term
  simp only [le_refl, if_true, Int.toNat_zero]
  rw [mkOfMem_one_zero]
  rfl

private lemma toRightExtRees_apply_val_aux (I J : Ideal R) (f : doubleExtRees I J) :
    ((toRightExtRees I J f :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) :
        LaurentPolynomial J.AssociatedGraded) = phiFun I J f := rfl

lemma toRightExtRees_apply_val (I J : Ideal R) (f : doubleExtRees I J) :
    ((toRightExtRees I J f :
      (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra) :
        LaurentPolynomial J.AssociatedGraded) = phiFun I J f :=
  toRightExtRees_apply_val_aux I J f

private lemma mkOfMem_component_same (J : Ideal R) {n : ℕ} {x : R}
    (hx : x ∈ J ^ n) :
    (mkOfMem J n x) n = Submodule.Quotient.mk (⟨x, hx⟩ : ↥(J ^ n)) := by
  rw [mkOfMem_of_mem hx, Ideal.AssociatedGraded.mk_apply]
  exact DirectSum.of_eq_same n _

private lemma mkOfMem_component_ne (J : Ideal R) {n b : ℕ} (hne : b ≠ n) (x : R) :
    (mkOfMem J n x) b = 0 := by
  classical
  by_cases hx : x ∈ J ^ n
  · rw [mkOfMem_of_mem hx, Ideal.AssociatedGraded.mk_apply]
    exact DirectSum.of_eq_of_ne n b _ hne
  · have h0 : mkOfMem J n x = 0 := by
      simp [mkOfMem, hx]
    rw [h0]
    simp

private lemma coeff_mem_succ_of_phi_eq_zero (I J : Ideal R) (f : doubleExtRees I J)
    (hphi : phiFun I J f = 0) (a : ℤ) (b : ℕ) :
    ((f : AddMonoidAlgebra R (ℤ × ℤ)).coeff (a, (b : ℤ))) ∈ J ^ (b + 1) := by
  classical
  let F : ℤ × ℤ →₀ R := ((f : AddMonoidAlgebra R (ℤ × ℤ))).coeff
  let s : Finset (ℤ × ℤ) := F.support.filter (fun p => p.1 = a ∧ 0 ≤ p.2)
  have hsum0 : (∑ p ∈ s, mkOfMem J p.2.toNat (F p)) = 0 := by
    have h := phi_coeff I J f a
    rw [hphi] at h
    have h0 : (0 : LaurentPolynomial J.AssociatedGraded).coeff a = 0 := by simp
    rw [h0] at h
    exact h.symm
  let p0 : ℤ × ℤ := (a, (b : ℤ))
  have hcomp : (∑ p ∈ s, (mkOfMem J p.2.toNat (F p)) b) = 0 := by
    have h := congrArg (fun x : J.AssociatedGraded => x b) hsum0
    simpa [DirectSum.sum_apply, s, F] using h
  by_cases hp0 : p0 ∈ s
  · have hsingle : (mkOfMem J p0.2.toNat (F p0)) b = 0 := by
      rw [Finset.sum_eq_single p0] at hcomp
      · exact hcomp
      · intro p hpS hne
        have hp1 : p.1 = a := (Finset.mem_filter.mp hpS).2.1
        have hp2 : 0 ≤ p.2 := (Finset.mem_filter.mp hpS).2.2
        have hne_nat : b ≠ p.2.toNat := by
          intro h
          apply hne
          have hp2eq : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg hp2
          ext
          · exact hp1
          · show p.2 = (b : ℤ)
            rw [← hp2eq, h]
        exact mkOfMem_component_ne J hne_nat (F p)
      · intro hp0not
        exact absurd hp0 hp0not
    have hb_nat : p0.2.toNat = b := by simp [p0]
    rw [hb_nat] at hsingle
    have hcoeffIn : F p0 ∈ J ^ b := by
      have h := coeff_mem I J f p0
      simpa [F, p0] using Ideal.mul_le_right h
    rw [mkOfMem_component_same J hcoeffIn] at hsingle
    have hmem : F p0 ∈ J ^ (b + 1) :=
      (Ideal.gradedPiece_mk_eq_zero_iff (I := J) (n := b)
        (⟨F p0, hcoeffIn⟩ : ↥(J ^ b))).mp hsingle
    simpa [F, p0] using hmem
  · have hF0 : F p0 = 0 := by
      by_contra hF0ne
      apply hp0
      simp only [s, Finset.mem_filter, Finsupp.mem_support_iff]
      refine ⟨hF0ne, rfl, ?_⟩
      simp [p0]
    show F p0 ∈ J ^ (b + 1)
    rw [hF0]
    exact zero_mem _

/-- If `f ∈ B(I, J)` maps to zero in `(I G_J)[t; t⁻¹]`, then `u^m f` is a multiple of `v`. -/
theorem ker_toRightExtRees_u_torsion (I J : Ideal R) (f : doubleExtRees I J)
    (hf : toRightExtRees I J f = 0) :
    ∃ m : ℕ, u I J ^ m * f ∈ Ideal.span {v I J} := by
  classical
  have hphi : phiFun I J f = 0 := by
    have h := congrArg (fun x : (I.map (algebraMap R J.AssociatedGraded)).extendedReesAlgebra =>
      (x : LaurentPolynomial J.AssociatedGraded)) hf
    simpa [toRightExtRees_apply_val] using h
  have hmem := fun a b => coeff_mem_succ_of_phi_eq_zero I J f hphi a b
  let m : ℕ := ((f : AddMonoidAlgebra R (ℤ × ℤ)).coeff.support).sup
    (fun p : ℤ × ℤ => p.1.toNat)
  have hm_bound : ∀ p ∈ (f : AddMonoidAlgebra R (ℤ × ℤ)).coeff.support,
      p.1 ≤ (m : ℤ) := by
    intro p hp
    have hle : p.1.toNat ≤ m := Finset.le_sup (f := fun p : ℤ × ℤ => p.1.toNat) hp
    exact int_le_nat_of_toNat_le hle
  let umf : AddMonoidAlgebra R (ℤ × ℤ) :=
    (((u I J) ^ m * f : doubleExtRees I J) : AddMonoidAlgebra R (ℤ × ℤ))
  have humf_val : umf = AddMonoidAlgebra.single (-(m : ℤ), 0) 1 *
      (f : AddMonoidAlgebra R (ℤ × ℤ)) := by
    dsimp only [umf]
    rw [Subalgebra.coe_mul, u_pow_val]
  let gval : AddMonoidAlgebra R (ℤ × ℤ) :=
    AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1 * umf
  have hg_coeff : ∀ q : ℤ × ℤ,
      gval.coeff q = ((f : AddMonoidAlgebra R (ℤ × ℤ)).coeff
        ((m : ℤ) + q.1, q.2 - 1)) := by
    intro q
    dsimp only [gval]
    rw [AddMonoidAlgebra.coeff_single_mul_apply]
    rw [humf_val, AddMonoidAlgebra.coeff_single_mul_apply]
    have harg : -(-(m : ℤ), (0 : ℤ)) + (-((0 : ℤ), (1 : ℤ)) + q) =
        ((m : ℤ) + q.1, q.2 - 1) := by
      ext <;> simp <;> ring
    rw [harg]
    simp
  have hgmem : gval ∈ doubleExtRees I J := by
    rw [mem_iff I J]
    intro q
    rw [hg_coeff q]
    let p : ℤ × ℤ := ((m : ℤ) + q.1, q.2 - 1)
    change ((f : AddMonoidAlgebra R (ℤ × ℤ)).coeff p) ∈
      I ^ q.1.toNat * J ^ q.2.toNat
    by_cases hp : p ∈ (f : AddMonoidAlgebra R (ℤ × ℤ)).coeff.support
    · have hp1_le : p.1 ≤ (m : ℤ) := hm_bound p hp
      have hq1 : q.1 ≤ 0 := by dsimp only [p] at hp1_le; omega
      have hq1n : q.1.toNat = 0 := Int.toNat_of_nonpos hq1
      rw [hq1n]
      by_cases hq2 : q.2 ≤ 0
      · have hq2n : q.2.toNat = 0 := Int.toNat_of_nonpos hq2
        rw [hq2n]
        simp
      · have hq2pos : 0 < q.2 := by omega
        let b : ℕ := (q.2 - 1).toNat
        have hb_int : (b : ℤ) = q.2 - 1 := by
          dsimp only [b]
          exact Int.toNat_of_nonneg (by omega)
        have hpb : p = (p.1, (b : ℤ)) := by
          dsimp only [p]
          ext <;> simp [hb_int]
        have hmemJ := hmem p.1 b
        rw [← hpb] at hmemJ
        have hbeq : b + 1 = q.2.toNat := by
          have h1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by push_cast; ring
          have h2 : (q.2.toNat : ℤ) = q.2 := Int.toNat_of_nonneg (by omega)
          have h3 : ((b + 1 : ℕ) : ℤ) = (q.2.toNat : ℤ) := by
            rw [h1, hb_int, h2]; omega
          exact_mod_cast h3
        rw [hbeq] at hmemJ
        simpa using hmemJ
    · rw [Finsupp.notMem_support_iff.mp hp]
      exact zero_mem _
  let gB : doubleExtRees I J := ⟨gval, hgmem⟩
  have h_eq : ((u I J) ^ m * f : doubleExtRees I J) = v I J * gB := by
    apply Subtype.ext
    change umf = ((v I J : doubleExtRees I J) :
      AddMonoidAlgebra R (ℤ × ℤ)) * gval
    dsimp only [gval]
    rw [v_val, humf_val]
    have hprod : AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) (1 : R) *
        AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : R) =
          AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : R) := by
      rw [AddMonoidAlgebra.single_mul_single]
      have hdeg : ((0 : ℤ), (-1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ)) := by
        ext <;> simp
      rw [hdeg]
      simp
    have hone : (AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : R) :
        AddMonoidAlgebra R (ℤ × ℤ)) = 1 := by
      rw [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl]
      exact (AddMonoidAlgebra.one_def (R := R) (M := ℤ × ℤ)).symm
    rw [← mul_assoc (AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) (1 : R)),
      hprod, hone, one_mul]
  refine ⟨m, ?_⟩
  rw [h_eq]
  have htwo : (Ideal.span {v I J}).IsTwoSided := Ideal.instIsTwoSided (Ideal.span {v I J})
  exact htwo.mul_mem_of_left gB (Ideal.mem_span_singleton_self (v I J))

end doubleExtRees
end HodgeAtoms
