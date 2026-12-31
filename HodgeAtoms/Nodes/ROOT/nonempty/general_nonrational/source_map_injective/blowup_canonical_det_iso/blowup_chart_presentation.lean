module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Presentation
import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

variable {A : Type*} [CommRing A]

/-- One-variable step: in `B[X]`, if `a` is a non-zero-divisor and `g` is a
non-zero-divisor modulo `a`, then `a` is a non-zero-divisor modulo
`aX - g`: if `a * p` lies in `(aX - g)` then `p` does. Proof by induction on
the degree of `p`: the top coefficient of `p` lies in `(a)` (it is killed
modulo `a` by `g`), subtract a multiple of `aX - g` to lower the degree. -/
theorem mem_span_C_mul_X_sub_C_of_C_mul_mem {B : Type*} [CommRing B] {a g : B}
    (ha : a ∈ nonZeroDivisors B)
    (hg : ∀ b : B, g * b ∈ Ideal.span {a} → b ∈ Ideal.span {a})
    {p : Polynomial B}
    (hp : Polynomial.C a * p ∈
      Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C g}) :
    p ∈ Ideal.span {Polynomial.C a * Polynomial.X - Polynomial.C g} := by
  classical
  by_cases ha0 : a = 0
  · have hsub : ∀ b : B, b = 0 :=
      fun b => (mem_nonZeroDivisors_iff.mp ha).1 b (by rw [ha0, zero_mul])
    have hp0 : p = 0 := by
      ext n
      rw [hsub (p.coeff n)]
      simp
    rw [hp0]
    exact Ideal.zero_mem _
  set L : Polynomial B := Polynomial.C a * Polynomial.X - Polynomial.C g with hLdef
  have haN : ∀ {x y : B}, a * x = a * y → x = y := by
    intro x y hxy
    have h0 : a * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).1 (x - y) h0)
  have hnatC : ∀ p : Polynomial B, (Polynomial.C a * p).natDegree = p.natDegree := by
    intro p
    by_cases hp : p = 0
    · simp [hp]
    · apply le_antisymm
      · rw [mul_comm]
        exact Polynomial.natDegree_mul_C_le p a
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_C_mul]
        intro hzero
        exact (Polynomial.leadingCoeff_ne_zero.mpr hp)
          ((mem_nonZeroDivisors_iff.mp ha).1 _ hzero)
  have hLcoeff1 : L.coeff 1 = a := by simp [hLdef]
  have hLdeg : L.natDegree = 1 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_sub_le _ _).trans ?_
      have h1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
        have heq : Polynomial.C a * Polynomial.X = Polynomial.monomial 1 a := by
          rw [← pow_one (Polynomial.X : Polynomial B), Polynomial.C_mul_X_pow_eq_monomial]
        rw [heq]
        exact Polynomial.natDegree_monomial_le a
      simp [h1]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hLcoeff1]; exact ha0)
  have hLlead : L.leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hLdeg]
    exact hLcoeff1
  have hLlead_ne : L.leadingCoeff ≠ 0 := by rw [hLlead]; exact ha0
  have hcoeffL : ∀ (q : Polynomial B) (k : ℕ),
      (L * q).coeff (k + 1) = a * q.coeff k - g * q.coeff (k + 1) := by
    intro q k
    simp [hLdef, sub_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, mul_assoc]
  have key : ∀ n : ℕ, ∀ p : Polynomial B, p.natDegree = n →
      Polynomial.C a * p ∈ Ideal.span {L} → p ∈ Ideal.span {L} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro p hndeg hp
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
      by_cases hn0 : n = 0
      · subst hn0
        have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hndeg
        have hq0 : q = 0 := by
          by_contra hqne
          have h1 : (Polynomial.C a * p).natDegree = 0 := by
            rw [hnatC _, hndeg]
          have hmulne : L.leadingCoeff * q.leadingCoeff ≠ 0 := by
            rw [hLlead]
            intro hzero
            exact (Polynomial.leadingCoeff_ne_zero.mpr hqne)
              ((mem_nonZeroDivisors_iff.mp ha).1 _ hzero)
          have h2 : (L * q).natDegree = 1 + q.natDegree := by
            rw [Polynomial.natDegree_mul' hmulne, hLdeg]
          rw [← hq] at h2
          omega
        rw [hq0, mul_zero] at hq
        have hc : a * p.coeff 0 = 0 := by
          have hcc := congrArg (fun r : Polynomial B => r.coeff 0) hq
          simpa [Polynomial.coeff_C_mul] using hcc
        have hz : p.coeff 0 = 0 := (mem_nonZeroDivisors_iff.mp ha).1 _ hc
        rw [hpC, hz, map_zero]
        exact Ideal.zero_mem _
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hpne : p ≠ 0 := by
          intro h
          rw [h, Polynomial.natDegree_zero] at hndeg
          omega
        have hqne : q ≠ 0 := by
          intro h
          rw [h, mul_zero] at hq
          have hdeg0 := congrArg Polynomial.natDegree hq
          rw [hnatC _, hndeg] at hdeg0
          simp only [Polynomial.natDegree_zero] at hdeg0
          omega
        have hdegq : q.natDegree = k := by
          have h1 : (Polynomial.C a * p).natDegree = k + 1 := by
            rw [hnatC _, hndeg]
          have hmulne : L.leadingCoeff * q.leadingCoeff ≠ 0 := by
            rw [hLlead]
            intro hzero
            exact (Polynomial.leadingCoeff_ne_zero.mpr hqne)
              ((mem_nonZeroDivisors_iff.mp ha).1 _ hzero)
          have h2 : (L * q).natDegree = 1 + q.natDegree := by
            rw [Polynomial.natDegree_mul' hmulne, hLdeg]
          rw [← hq] at h2
          omega
        have hqc1 : q.coeff (k + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have htop : q.coeff k = p.coeff (k + 1) := by
          have heq := congrArg (fun r : Polynomial B => r.coeff (k + 1)) hq
          rw [hcoeffL q k, hqc1, mul_zero, sub_zero, Polynomial.coeff_C_mul] at heq
          exact haN heq.symm
        have hgmem : g * p.coeff (k + 1) ∈ Ideal.span {a} := by
          by_cases hk0 : k = 0
          · subst hk0
            have heq0 := congrArg (fun r : Polynomial B => r.coeff 0) hq
            have hcoeff0 : (L * q).coeff 0 = -g * q.coeff 0 := by
              simp [hLdef, sub_mul, Polynomial.coeff_C_mul, mul_assoc]
            rw [hcoeff0, Polynomial.coeff_C_mul] at heq0
            have hgeq : g * p.coeff 1 = -(a * p.coeff 0) := by
              have h1 : p.coeff 1 = q.coeff 0 := htop.symm
              rw [h1, heq0]
              simp
            rw [hgeq]
            exact Submodule.neg_mem _
              ((Ideal.span {a}).mul_mem_right _ (Ideal.subset_span rfl))
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have heq := congrArg (fun r : Polynomial B => r.coeff (k' + 1)) hq
            have hcoeffk : (L * q).coeff (k' + 1) =
                a * q.coeff k' - g * q.coeff (k' + 1) := hcoeffL q k'
            rw [hcoeffk, Polynomial.coeff_C_mul] at heq
            have hgeq : g * p.coeff (k' + 1 + 1) =
                a * (q.coeff k' - p.coeff (k' + 1)) := by
              linear_combination heq - g * htop
            rw [hgeq]
            exact (Ideal.span {a}).mul_mem_right _ (Ideal.subset_span rfl)
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hg _ hgmem)
        -- `hb : p.coeff (k+1) = a * b`
        set p1 : Polynomial B := p - Polynomial.C b * Polynomial.X ^ k * L with hp1def
        have hp1deg : p1.natDegree ≤ k := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          have hrw : Polynomial.C b * Polynomial.X ^ k * L =
              Polynomial.C b * (L * Polynomial.X ^ k) := by ring
          have hcoeffLpow : (Polynomial.C b * Polynomial.X ^ k * L).coeff m =
              b * L.coeff (m - k) := by
            rw [hrw, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
              if_pos (by omega : k ≤ m)]
          rw [hp1def, Polynomial.coeff_sub, hcoeffLpow]
          by_cases hm1 : m = k + 1
          · subst hm1
            rw [show k + 1 - k = 1 by omega, hLcoeff1, hb, mul_comm a b, sub_self]
          · have hpm : p.coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hLm : L.coeff (m - k) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hLdeg]; omega)
            simp [hpm, hLm]
        have hp1mem : Polynomial.C a * p1 ∈ Ideal.span {L} := by
          have hterm : Polynomial.C a * (Polynomial.C b * Polynomial.X ^ k * L) ∈
              Ideal.span {L} := by
            rw [show Polynomial.C a * (Polynomial.C b * Polynomial.X ^ k * L) =
                (Polynomial.C a * Polynomial.C b * Polynomial.X ^ k) * L by ring]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
          rw [hp1def, mul_sub]
          exact Ideal.sub_mem _ hp hterm
        have hp1in : p1 ∈ Ideal.span {L} :=
          IH p1.natDegree (by omega) p1 rfl hp1mem
        have hpeq : p = p1 + Polynomial.C b * Polynomial.X ^ k * L := by
          rw [hp1def, sub_add_cancel]
        rw [hpeq]
        refine Ideal.add_mem _ hp1in ?_
        rw [show Polynomial.C b * Polynomial.X ^ k * L =
            (Polynomial.C b * Polynomial.X ^ k) * L by ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact key p.natDegree p rfl hp

/-- An initial segment of a regular sequence (dropping the last element) is
regular. -/
theorem isRegular_of_append_singleton {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {rs : List R} {x : R}
    (h : RingTheory.Sequence.IsRegular M (rs ++ [x])) :
    RingTheory.Sequence.IsRegular M rs := by
  induction rs generalizing M with
  | nil =>
    rw [RingTheory.Sequence.isRegular_iff] at h ⊢
    refine ⟨by simp, ?_⟩
    simp only [Ideal.ofList_nil, Submodule.bot_smul]
    intro htop
    apply h.2
    apply le_antisymm _ le_top
    rw [htop]
    exact bot_le
  | cons r rs ih =>
    simp only [List.cons_append] at h
    rw [RingTheory.Sequence.isRegular_cons_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- The head of a regular sequence on the ring itself is a non-zero-divisor. -/
theorem mem_nonZeroDivisors_of_isRegular_cons {R : Type*} [CommRing R] {a : R}
    {rs : List R} (h : RingTheory.Sequence.IsRegular R (a :: rs)) :
    a ∈ nonZeroDivisors R := by
  have hsmul := ((TauCeti.isRegular_cons_iff_isRegular_quotient a rs).mp h).1
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun c hc => hsmul (by dsimp only; rw [smul_eq_mul, smul_eq_mul, hc, mul_zero]), fun c hc =>
    hsmul (by dsimp only; rw [smul_eq_mul, smul_eq_mul, mul_comm a c, hc, mul_zero])⟩

/-- Last element of a regular sequence: if `x * c` lies in the ideal generated
by the preceding elements `rs`, then `c` does too. -/
theorem mem_ofList_of_mul_mem_ofList_append_singleton :
    ∀ (n : ℕ) {R : Type*} [CommRing R] (rs : List R), rs.length = n → ∀ (x c : R),
      RingTheory.Sequence.IsRegular R (rs ++ [x]) → x * c ∈ Ideal.ofList rs →
      c ∈ Ideal.ofList rs := by
  intro n
  induction n with
  | zero =>
    intro R _ rs hlen x c h hc
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp hlen
    simp only [Ideal.ofList_nil, Ideal.mem_bot] at hc ⊢
    have hsmul : IsSMulRegular R x :=
      ((TauCeti.isRegular_cons_iff_isRegular_quotient x []).mp h).1
    exact hsmul (by dsimp only; rw [smul_eq_mul, smul_eq_mul, hc, mul_zero])
  | succ n ih =>
    intro R _ rs hlen x c h hc
    obtain ⟨r, rs', rfl⟩ : ∃ r rs', rs = r :: rs' :=
      List.exists_cons_of_ne_nil (by
        intro hrs
        rw [hrs] at hlen
        simp at hlen)
    have hlen' : rs'.length = n := by
      simp only [List.length_cons] at hlen
      omega
    simp only [List.cons_append] at h
    obtain ⟨-, hquot⟩ :=
      (TauCeti.isRegular_cons_iff_isRegular_quotient r (rs' ++ [x])).mp h
    rw [List.map_append] at hquot
    simp only [List.map_cons, List.map_nil] at hquot
    have hcmem : (Ideal.Quotient.mk (Ideal.span {r})) x *
          (Ideal.Quotient.mk (Ideal.span {r})) c ∈
        Ideal.ofList (rs'.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
      have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {r})) hc
      have hr0 : (Ideal.Quotient.mk (Ideal.span {r})) r = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hspan : (Ideal.span {r}).map (Ideal.Quotient.mk (Ideal.span {r})) = ⊥ := by
        rw [Ideal.map_span, Set.image_singleton, hr0]
        exact Ideal.span_singleton_eq_bot.mpr rfl
      rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_ofList, hspan, bot_sup_eq] at hmem
      rwa [map_mul] at hmem
    have hcq := ih (rs'.map (Ideal.Quotient.mk (Ideal.span {r})))
      (by simp [hlen']) _ _ hquot hcmem
    rw [← Ideal.map_ofList] at hcq
    have hccomap : c ∈ Ideal.comap (Ideal.Quotient.mk (Ideal.span {r}))
        ((Ideal.ofList rs').map (Ideal.Quotient.mk (Ideal.span {r}))) := hcq
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _] at hccomap
    have hcomapbot : Ideal.comap (Ideal.Quotient.mk (Ideal.span {r}))
        (⊥ : Ideal (R ⧸ Ideal.span {r})) = Ideal.span {r} := by
      ext y
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem]
    rw [hcomapbot] at hccomap
    rw [Ideal.ofList_cons, sup_comm]
    exact hccomap

/-- Constants map to the quotient algebra map: `mk (C x) = algebraMap x`. -/
theorem quotient_mk_C_eq_algebraMap {σ : Type*}
    {I : Ideal (MvPolynomial σ A)} (x : A) :
    Ideal.Quotient.mk I (MvPolynomial.C x) = algebraMap A (MvPolynomial σ A ⧸ I) x := by
  rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.comp_apply, MvPolynomial.algebraMap_eq]

/-- The `g 0` condition in the one-variable quotient: if `g 0 * b` lies in
`(a)` in `A[U]/(aU_j - g_j)`, then `b` does, for a permuted regular sequence.
Coefficientwise modulo `a`, using the last-element lemma. -/
theorem mem_span_algebraMap_of_mul_mem {n : ℕ} {a : A} {g : Fin (n + 1) → A}
    (hl' : RingTheory.Sequence.IsRegular A ((a :: List.ofFn (fun j : Fin n => g j.succ)) ++ [g 0]))
    {b : MvPolynomial (Fin n) A ⧸
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)}
    (hb : algebraMap A _ (g 0) * b ∈ Ideal.span {algebraMap A _ a}) :
    b ∈ Ideal.span {algebraMap A _ a} := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hmem : MvPolynomial.C (g 0) * p - MvPolynomial.C a * s0 ∈
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, quotient_mk_C_eq_algebraMap (g 0), quotient_mk_C_eq_algebraMap a,
      hs, sub_self]
  set Φ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) (A ⧸ Ideal.span {a}) :=
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {a})) with hΦdef
  have hΦCa : Φ (MvPolynomial.C a) = 0 := by
    rw [hΦdef, MvPolynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
  have hΦL : ∀ j : Fin n, Φ (MvPolynomial.C a * MvPolynomial.X j -
        MvPolynomial.C (g j.succ)) =
      -MvPolynomial.C ((Ideal.Quotient.mk (Ideal.span {a})) (g j.succ)) := by
    intro j
    simp [hΦdef, map_sub, map_mul, hΦCa, MvPolynomial.map_X, MvPolynomial.map_C]
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hmem
  have hΦeq : Φ (MvPolynomial.C (g 0) * p - MvPolynomial.C a * s0) =
      ∑ i ∈ c.support, Φ (c i * (MvPolynomial.C a * MvPolynomial.X i -
        MvPolynomial.C (g i.succ))) := by
    rw [← hc]
    have hsumwit : c.sum (fun i a_ => a_ * (MvPolynomial.C a * MvPolynomial.X i -
          MvPolynomial.C (g i.succ))) =
        ∑ i ∈ c.support, c i * (MvPolynomial.C a * MvPolynomial.X i -
          MvPolynomial.C (g i.succ)) := rfl
    rw [hsumwit]
    exact map_sum Φ _ _
  have hcoeffν : ∀ ν : Fin n →₀ ℕ,
      (Ideal.Quotient.mk (Ideal.span {a})) (g 0) * (Φ p).coeff ν ∈
        Ideal.span (Set.range fun j : Fin n =>
          (Ideal.Quotient.mk (Ideal.span {a})) (g j.succ)) := by
    intro ν
    have heq := congrArg (fun r : MvPolynomial (Fin n) (A ⧸ Ideal.span {a}) =>
      r.coeff ν) hΦeq
    have hΦg0 : Φ (MvPolynomial.C (g 0)) =
        MvPolynomial.C ((Ideal.Quotient.mk (Ideal.span {a})) (g 0)) := by
      rw [hΦdef, MvPolynomial.map_C]
    simp only [map_sub, map_mul, hΦCa, hΦg0, zero_mul, sub_zero,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at heq
    rw [heq]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hΦCg : Φ (MvPolynomial.C (g i.succ)) =
        MvPolynomial.C ((Ideal.Quotient.mk (Ideal.span {a})) (g i.succ)) := by
      rw [hΦdef, MvPolynomial.map_C]
    rw [hΦCg]
    have hterm2 : Φ (c i) * (0 - MvPolynomial.C
          ((Ideal.Quotient.mk (Ideal.span {a})) (g i.succ))) =
        -(MvPolynomial.C ((Ideal.Quotient.mk (Ideal.span {a})) (g i.succ)) * Φ (c i)) := by ring
    rw [hterm2]
    simp only [MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul]
    have hmem1 : (Ideal.Quotient.mk (Ideal.span {a})) (g i.succ) ∈
        Ideal.span (Set.range fun j : Fin n =>
          (Ideal.Quotient.mk (Ideal.span {a})) (g j.succ)) :=
      Ideal.subset_span ⟨i, rfl⟩
    exact Submodule.neg_mem _ ((Ideal.span _).mul_mem_right _ hmem1)
  have hregquot : RingTheory.Sequence.IsRegular (A ⧸ Ideal.span {a})
      (((List.ofFn (fun j : Fin n => g j.succ)).map (Ideal.Quotient.mk (Ideal.span {a}))) ++
        [(Ideal.Quotient.mk (Ideal.span {a})) (g 0)]) := by
    have hl'2 : RingTheory.Sequence.IsRegular A
        (a :: (List.ofFn (fun j : Fin n => g j.succ)) ++ [g 0]) := by
      rwa [List.cons_append] at hl'
    have h := ((TauCeti.isRegular_cons_iff_isRegular_quotient a
      ((List.ofFn (fun j : Fin n => g j.succ)) ++ [g 0])).mp hl'2).2
    simpa [List.map_append] using h
  have hofListmap : Ideal.ofList
        ((List.ofFn (fun j : Fin n => g j.succ)).map (Ideal.Quotient.mk (Ideal.span {a}))) =
      Ideal.span (Set.range fun j : Fin n =>
        (Ideal.Quotient.mk (Ideal.span {a})) (g j.succ)) := by
    have hset : {r | r ∈ ((List.ofFn (fun j : Fin n => g j.succ)).map
          (Ideal.Quotient.mk (Ideal.span {a})))} =
        Set.range fun j : Fin n => (Ideal.Quotient.mk (Ideal.span {a})) (g j.succ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact List.mem_map.mpr ⟨g j.succ, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
    exact congrArg Ideal.span hset
  have hlast : ∀ ν : Fin n →₀ ℕ, (Φ p).coeff ν ∈
      Ideal.ofList ((List.ofFn (fun j : Fin n => g j.succ)).map
        (Ideal.Quotient.mk (Ideal.span {a}))) := by
    intro ν
    apply mem_ofList_of_mul_mem_ofList_append_singleton _ _ rfl _ _ hregquot
    rw [hofListmap]
    exact hcoeffν ν
  have hcoeffA : ∀ ν : Fin n →₀ ℕ, p.coeff ν ∈
      Ideal.span {a} ⊔ Ideal.span (Set.range (fun j : Fin n => g j.succ)) := by
    intro ν
    have h1 : (Φ p).coeff ν ∈
        Ideal.span (Set.range fun j : Fin n =>
          (Ideal.Quotient.mk (Ideal.span {a})) (g j.succ)) := by
      rw [← hofListmap]
      exact hlast ν
    rw [MvPolynomial.coeff_map] at h1
    have hcomapbot : Ideal.comap (Ideal.Quotient.mk (Ideal.span {a}))
        (⊥ : Ideal (A ⧸ Ideal.span {a})) = Ideal.span {a} := by
      ext y
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem]
    have hmap : (Ideal.span (Set.range (fun j : Fin n => g j.succ))).map
        (Ideal.Quotient.mk (Ideal.span {a})) =
        Ideal.span (Set.range fun j : Fin n =>
          (Ideal.Quotient.mk (Ideal.span {a})) (g j.succ)) := by
      rw [Ideal.map_span, ← Set.range_comp, Function.comp_def]
    have hcomap := Ideal.comap_map_of_surjective
      (Ideal.Quotient.mk (Ideal.span {a})) Ideal.Quotient.mk_surjective
      (Ideal.span (Set.range (fun j : Fin n => g j.succ)))
    rw [hmap, hcomapbot, sup_comm] at hcomap
    exact hcomap ▸ Ideal.mem_comap.mpr h1
  have hpB : p ∈ Ideal.span {MvPolynomial.C a} ⊔
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ) := by
    have hmapCeq : (Ideal.span {a} ⊔ Ideal.span (Set.range (fun j : Fin n => g j.succ))).map
          (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) =
        Ideal.span {MvPolynomial.C a} ⊔
          Ideal.span (Set.range fun j : Fin n => MvPolynomial.C (g j.succ)) := by
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
        ← Set.range_comp, Function.comp_def]
    have hle : Ideal.span (Set.range fun j : Fin n => MvPolynomial.C (g j.succ)) ≤
        Ideal.span {MvPolynomial.C a} ⊔
          AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a
            (fun j : Fin n => g j.succ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.mem_sup.2 ⟨MvPolynomial.C a * MvPolynomial.X j, ?_,
        -(MvPolynomial.C a * MvPolynomial.X j - MvPolynomial.C (g j.succ)), ?_, by ring⟩
      · have hCa : (MvPolynomial.C a : MvPolynomial (Fin n) A) ∈
            Ideal.span {(MvPolynomial.C a : MvPolynomial (Fin n) A)} :=
          Ideal.mem_span_singleton_self _
        exact Ideal.mul_mem_right _ _ hCa
      · have hLj : (MvPolynomial.C a * MvPolynomial.X j - MvPolynomial.C (g j.succ)) ∈
            AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ) :=
          Ideal.subset_span ⟨j, rfl⟩
        exact Submodule.neg_mem _ hLj
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun ν _ => ?_
    have hCmem : MvPolynomial.C (p.coeff ν) ∈ Ideal.span {MvPolynomial.C a} ⊔
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ) := by
      have hmap := Ideal.mem_map_of_mem (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) (hcoeffA ν)
      rw [hmapCeq] at hmap
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmap
      exact huv ▸ Ideal.add_mem _ (Ideal.mem_sup_left hu) (hle hv)
    have hmono : MvPolynomial.monomial ν (p.coeff ν) =
        MvPolynomial.C (p.coeff ν) * MvPolynomial.monomial ν 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmono]
    exact Ideal.mul_mem_right _ _ hCmem
  have hmapmk0 : (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a
        (fun j : Fin n => g j.succ)).map (Ideal.Quotient.mk
        (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a
          (fun j : Fin n => g j.succ))) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk
    (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ))) hpB
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, quotient_mk_C_eq_algebraMap a, hmapmk0, sup_bot_eq] at hmem
  exact hmem

/-- `finSuccEquiv` on constants. -/
theorem finSuccEquiv_C {A : Type*} [CommRing A] {n : ℕ} (x : A) :
    MvPolynomial.finSuccEquiv A n (MvPolynomial.C x) =
      Polynomial.C (MvPolynomial.C x) := by
  simp [MvPolynomial.finSuccEquiv_apply]

/-- `finSuccEquiv` on the zeroth relation, in ring-hom form. -/
theorem finSuccEquiv_C_mul_X_zero {A : Type*} [CommRing A] {n : ℕ} (a : A)
    (g : Fin (n + 1) → A) :
    (MvPolynomial.finSuccEquiv A n :
        MvPolynomial (Fin (n + 1)) A →+* Polynomial (MvPolynomial (Fin n) A))
        (MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C (g 0)) =
      Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)) := by
  show MvPolynomial.finSuccEquiv A n
      (MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C (g 0)) = _
  rw [map_sub, map_mul, finSuccEquiv_C a, finSuccEquiv_C (g 0),
    show MvPolynomial.finSuccEquiv A n (MvPolynomial.X 0) = Polynomial.X from
      MvPolynomial.finSuccEquiv_X_zero]

/-- `finSuccEquiv` on the successor relations, in ring-hom form. -/
theorem finSuccEquiv_C_mul_X_succ {A : Type*} [CommRing A] {n : ℕ} (a : A)
    (g : Fin (n + 1) → A) (k : Fin n) :
    (MvPolynomial.finSuccEquiv A n :
        MvPolynomial (Fin (n + 1)) A →+* Polynomial (MvPolynomial (Fin n) A))
        (MvPolynomial.C a * MvPolynomial.X k.succ - MvPolynomial.C (g k.succ)) =
      Polynomial.C (MvPolynomial.C a * MvPolynomial.X k - MvPolynomial.C (g k.succ)) := by
  show MvPolynomial.finSuccEquiv A n
      (MvPolynomial.C a * MvPolynomial.X k.succ - MvPolynomial.C (g k.succ)) = _
  rw [map_sub, map_mul, finSuccEquiv_C a, finSuccEquiv_C (g k.succ),
    show MvPolynomial.finSuccEquiv A n (MvPolynomial.X k.succ) =
      Polynomial.C (MvPolynomial.X k) from MvPolynomial.finSuccEquiv_X_succ,
    ← map_mul, ← map_sub]

/-- The kernel of `Polynomial.mapRingHom (Quotient.mk I)` is generated by the
constants from `I`. -/
theorem comap_mapRingHom_bot {B : Type*} [CommRing B] (I : Ideal B) :
    Ideal.comap (Polynomial.mapRingHom (Ideal.Quotient.mk I)) ⊥ =
      Ideal.map Polynomial.C I := by
  apply le_antisymm
  · intro y hy
    rw [Ideal.mem_comap, Ideal.mem_bot] at hy
    have hcoeffy : ∀ ν, y.coeff ν ∈ I := by
      intro ν
      have h0 := congrArg (fun r : Polynomial (B ⧸ I) => r.coeff ν) hy
      have hcoeffπ : ((Polynomial.mapRingHom (Ideal.Quotient.mk I)) y).coeff ν =
          (Ideal.Quotient.mk I) (y.coeff ν) := by
        rw [Polynomial.coe_mapRingHom]
        exact Polynomial.coeff_map _ ν
      rw [hcoeffπ] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0)
    rw [y.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun ν _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C (hcoeffy ν))
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simp only [Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- Transport step: if `a * p` lies in the presentation ideal of the
`(n+1)`-variable quotient, then `p` does, given that `a` is a non-zero-divisor
in the `n`-variable quotient and the `g 0` condition there. Via
`finSuccEquiv` and the one-variable polynomial step. -/
theorem mem_presentationIdeal_of_C_mul_mem {n : ℕ} {a : A} {g : Fin (n + 1) → A}
    (habarNZD : algebraMap A (MvPolynomial (Fin n) A ⧸
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a ∈
      nonZeroDivisors _)
    (hg1 : ∀ b : MvPolynomial (Fin n) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ),
      algebraMap A _ (g 0) * b ∈ Ideal.span {algebraMap A _ a} →
      b ∈ Ideal.span {algebraMap A _ a})
    {p : MvPolynomial (Fin (n + 1)) A}
    (hp : MvPolynomial.C a * p ∈
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g) :
    p ∈ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g := by
  set e := MvPolynomial.finSuccEquiv A n with hedef
  have heC : ∀ x : A, e (MvPolynomial.C x) = Polynomial.C (MvPolynomial.C x) :=
    fun x => finSuccEquiv_C x
  have he0 : e (MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C (g 0)) =
      Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)) :=
    finSuccEquiv_C_mul_X_zero a g
  have hes : ∀ k : Fin n, e (MvPolynomial.C a * MvPolynomial.X k.succ -
        MvPolynomial.C (g k.succ)) =
      Polynomial.C (MvPolynomial.C a * MvPolynomial.X k - MvPolynomial.C (g k.succ)) :=
    fun k => finSuccEquiv_C_mul_X_succ a g k
  have hp' : Polynomial.C (MvPolynomial.C a) * e p ∈
      Ideal.map (e : MvPolynomial (Fin (n + 1)) A →+* Polynomial (MvPolynomial (Fin n) A))
        (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g) := by
    have h := Ideal.mem_map_of_mem
      (e : MvPolynomial (Fin (n + 1)) A →+* Polynomial (MvPolynomial (Fin n) A)) hp
    have heCa : (e : MvPolynomial (Fin (n + 1)) A →+* Polynomial (MvPolynomial (Fin n) A))
        (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := heC a
    rwa [map_mul, heCa] at h
  set π : Polynomial (MvPolynomial (Fin n) A) →+*
      Polynomial (MvPolynomial (Fin n) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) :=
    Polynomial.mapRingHom (Ideal.Quotient.mk
      (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)))
    with hπdef
  have hπC : ∀ y : MvPolynomial (Fin n) A, π (Polynomial.C y) =
      Polynomial.C ((Ideal.Quotient.mk
        (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ))) y) := by
    intro y
    rw [hπdef]
    have h := congrFun (congrArg DFunLike.coe
      (Polynomial.mapRingHom_comp_C (Ideal.Quotient.mk
        (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ))))) y
    simpa only [RingHom.comp_apply] using h
  have hπX : π Polynomial.X = Polynomial.X := by
    simp [hπdef, Polynomial.mapRingHom]
  have hπL0 : π (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0))) =
      Polynomial.C (algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a) * Polynomial.X -
        Polynomial.C (algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) (g 0)) := by
    rw [map_sub, map_mul, hπX, hπC, hπC, quotient_mk_C_eq_algebraMap a,
      quotient_mk_C_eq_algebraMap (g 0)]
  have hπle : Ideal.map π (Ideal.map
        (e : MvPolynomial (Fin (n + 1)) A →+* Polynomial (MvPolynomial (Fin n) A))
        (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g)) ≤
      Ideal.span {π (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)))} := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    show AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g ≤
      Ideal.comap (π.comp (e : MvPolynomial (Fin (n + 1)) A →+*
        Polynomial (MvPolynomial (Fin n) A))) _
    show Ideal.span (Set.range fun j : Fin (n + 1) =>
      MvPolynomial.C a * MvPolynomial.X j - MvPolynomial.C (g j)) ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply]
    rcases j with ⟨_|k, hj⟩
    · have hj0 : (⟨0, hj⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      rw [hj0, hedef, finSuccEquiv_C_mul_X_zero]
      exact Ideal.mem_span_singleton_self _
    · have hjsucc : (⟨k + 1, hj⟩ : Fin (n + 1)) = Fin.succ ⟨k, by omega⟩ := Fin.ext rfl
      have hmemk : (MvPolynomial.C a * MvPolynomial.X ⟨k, by omega⟩ -
            MvPolynomial.C (g (Fin.succ ⟨k, by omega⟩))) ∈
          AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ) :=
        Ideal.subset_span ⟨⟨k, by omega⟩, rfl⟩
      rw [hjsucc, hedef, finSuccEquiv_C_mul_X_succ, hπC,
        Ideal.Quotient.eq_zero_iff_mem.mpr hmemk, map_zero]
      exact Ideal.zero_mem _
  have hπCa : π (Polynomial.C (MvPolynomial.C a)) =
      Polynomial.C (algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a) := by
    rw [hπC, quotient_mk_C_eq_algebraMap a]
  have hπmem : Polynomial.C (algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a) * π (e p) ∈
      Ideal.span {π (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)))} := by
    have h := hπle (Ideal.mem_map_of_mem π hp')
    rwa [map_mul, hπCa] at h
  have hp'mem0 : π (e p) ∈ Ideal.span {π (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)))} := by
    rw [hπL0] at hπmem
    have h1 := mem_span_C_mul_X_sub_C_of_C_mul_mem habarNZD hg1 hπmem
    rw [← hπL0] at h1
    exact h1
  have hkerπ : Ideal.comap π (⊥ : Ideal (Polynomial (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)))) =
      Ideal.map Polynomial.C (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) := by
    rw [hπdef]
    exact comap_mapRingHom_bot _
  have hp'mem' : e p ∈ Ideal.span {Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0))} ⊔ Ideal.map Polynomial.C (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) := by
    have hcomap : Ideal.comap π (Ideal.span {π (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)))}) =
        Ideal.span {Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0))} ⊔ Ideal.comap π ⊥ := by
      have hπsurj : Function.Surjective π := by
        rw [hπdef, Polynomial.coe_mapRingHom]
        exact Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
      rw [← Set.image_singleton, ← Ideal.map_span,
        Ideal.comap_map_of_surjective _ hπsurj _]
    have hmemcomap : e p ∈ Ideal.comap π (Ideal.span {π (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0)))}) :=
      Ideal.mem_comap.mpr hp'mem0
    rwa [hcomap, hkerπ] at hmemcomap
  have hpull : p ∈ Ideal.map
      (e.symm : Polynomial (MvPolynomial (Fin n) A) →+* MvPolynomial (Fin (n + 1)) A)
      (Ideal.span {Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0))} ⊔ Ideal.map Polynomial.C (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ))) :=
    (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mpr
      ⟨e p, hp'mem', AlgEquiv.symm_apply_apply e p⟩
  rw [Ideal.map_sup] at hpull
  have hle1 : Ideal.map
        (e.symm : Polynomial (MvPolynomial (Fin n) A) →+* MvPolynomial (Fin (n + 1)) A)
        (Ideal.span {Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0))}) ≤
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g := by
    rw [Ideal.map_span, Set.image_singleton]
    have hsymm0 : (e.symm : Polynomial (MvPolynomial (Fin n) A) →+*
          MvPolynomial (Fin (n + 1)) A)
        (Polynomial.C (MvPolynomial.C a) * Polynomial.X - Polynomial.C (MvPolynomial.C (g 0))) =
        MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C (g 0) := by
      show e.symm (Polynomial.C (MvPolynomial.C a) * Polynomial.X -
        Polynomial.C (MvPolynomial.C (g 0))) = _
      rw [← he0]
      exact AlgEquiv.symm_apply_apply e _
    rw [hsymm0]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨0, rfl⟩))
  have hle2 : Ideal.map
        (e.symm : Polynomial (MvPolynomial (Fin n) A) →+* MvPolynomial (Fin (n + 1)) A)
        (Ideal.map Polynomial.C (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ))) ≤
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    show Ideal.span (Set.range fun k : Fin n =>
      MvPolynomial.C a * MvPolynomial.X k - MvPolynomial.C (g k.succ)) ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have hsymmC : (e.symm : Polynomial (MvPolynomial (Fin n) A) →+*
          MvPolynomial (Fin (n + 1)) A)
        (Polynomial.C (MvPolynomial.C a * MvPolynomial.X k -
          MvPolynomial.C (g k.succ))) =
        MvPolynomial.C a * MvPolynomial.X k.succ - MvPolynomial.C (g k.succ) := by
      show e.symm (Polynomial.C (MvPolynomial.C a * MvPolynomial.X k -
        MvPolynomial.C (g k.succ))) = _
      apply e.injective
      rw [AlgEquiv.apply_symm_apply, hes k]
    rw [RingHom.comp_apply, hsymmC]
    have hmemk2 : (MvPolynomial.C a * MvPolynomial.X k.succ - MvPolynomial.C (g k.succ)) ∈
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g :=
      Ideal.subset_span ⟨k.succ, rfl⟩
    exact hmemk2
  exact sup_le hle1 hle2 hpull

/-- The image of `a` is a non-zero-divisor in the presentation quotient
`A[U]/(aU_j - g_j)` when `a :: g` is (a permutation of) a regular sequence in
a local Noetherian ring. Induction on the number of variables via
`mem_span_C_mul_X_sub_C_of_C_mul_mem`. -/
theorem algebraMap_mem_nonZeroDivisors_quotient_presentationIdeal_fin_of_forall_perm :
    ∀ (n : ℕ) {A : Type*} [CommRing A] [IsNoetherianRing A]
      (a : A) (g : Fin n → A)
      (hpermreg : ∀ l : List A, l.Perm (a :: List.ofFn g) →
        RingTheory.Sequence.IsRegular A l),
      algebraMap A (MvPolynomial (Fin n) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g) a ∈
        nonZeroDivisors _ := by
  intro n
  induction n with
  | zero =>
    intro A _ _ a g hpermreg
    have hpres0 : AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g = ⊥ := by
      simp [AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal]
    have haA : a ∈ nonZeroDivisors A := by
      apply mem_nonZeroDivisors_of_isRegular_cons (rs := [])
      have h1 : RingTheory.Sequence.IsRegular A (a :: List.ofFn g) :=
        hpermreg (a :: List.ofFn g) (List.Perm.refl _)
      simpa using h1
    have hpC : ∀ p : MvPolynomial (Fin 0) A,
        p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => rw [hp, hq, ← map_add, MvPolynomial.constantCoeff_C]
      | mul_X p i _ => exact absurd i.2 (Nat.not_lt_zero _)
    have hmkA : algebraMap A (MvPolynomial (Fin 0) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g) a =
        Ideal.Quotient.mk _ (MvPolynomial.C a) := by
      exact (quotient_mk_C_eq_algebraMap a).symm
    rw [mem_nonZeroDivisors_iff]
    have key0 : ∀ w : MvPolynomial (Fin 0) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g,
        algebraMap A _ a * w = 0 → w = 0 := by
      intro w hw
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [hpC p, hmkA, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hpres0,
        Ideal.mem_bot, ← map_mul] at hw
      have hac : a * MvPolynomial.constantCoeff p = 0 := by
        have hcc := congrArg MvPolynomial.constantCoeff hw
        simpa using hcc
      have hc0 : MvPolynomial.constantCoeff p = 0 :=
        (mem_nonZeroDivisors_iff.mp haA).1 _ hac
      rw [hpC p, hc0]
      simp only [map_zero]
    exact ⟨key0, fun c hc => key0 c (by rw [mul_comm]; exact hc)⟩
  | succ n ih =>
    intro A _ _ a g hpermreg
    have hperm1 : (a :: List.ofFn g).Perm ((a :: List.ofFn (fun j : Fin n => g j.succ)) ++ [g 0]) := by
      rw [List.ofFn_succ]
      exact List.Perm.cons a (by
        simpa using (List.perm_middle (l₁ := List.ofFn (fun i => g i.succ))
          (a := g 0) (l₂ := [])).symm)
    have hl' : RingTheory.Sequence.IsRegular A
        ((a :: List.ofFn (fun j : Fin n => g j.succ)) ++ [g 0]) :=
      hpermreg _ hperm1.symm
    have hpermreg' : ∀ l : List A, l.Perm (a :: List.ofFn (fun j : Fin n => g j.succ)) →
        RingTheory.Sequence.IsRegular A l := by
      intro l hl
      exact isRegular_of_append_singleton
        (hpermreg (l ++ [g 0]) ((hl.append_right [g 0]).trans hperm1.symm))
    have habarNZD : algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a ∈ nonZeroDivisors (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) :=
      ih a (fun j : Fin n => g j.succ) hpermreg'
    have hg1 : ∀ b : (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)), algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) (g 0) * b ∈ Ideal.span {algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a} → b ∈ Ideal.span {algebraMap A (MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ)) a} :=
      fun b hb => mem_span_algebraMap_of_mul_mem hl' hb
    -- Transport along `finSuccEquiv` and apply the one-variable step in `(MvPolynomial (Fin n) A ⧸ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a (fun j : Fin n => g j.succ))`.
    have hkey : ∀ p : MvPolynomial (Fin (n + 1)) A,
        MvPolynomial.C a * p ∈ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g →
        p ∈ AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g :=
      fun p hp => mem_presentationIdeal_of_C_mul_mem habarNZD hg1 hp
    rw [mem_nonZeroDivisors_iff]
    have key0 : ∀ w : MvPolynomial (Fin (n + 1)) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g,
        algebraMap A _ a * w = 0 → w = 0 := by
      intro w hw
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hmkA : algebraMap A (MvPolynomial (Fin (n + 1)) A ⧸
          AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g) a =
          Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        exact (quotient_mk_C_eq_algebraMap a).symm
      rw [hmkA, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hw
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hkey p hw)
    exact ⟨key0, fun c hc => key0 c (by rw [mul_comm]; exact hc)⟩
/-- The image of `a` is a non-zero-divisor in the presentation quotient
`A[U]/(aU_j - g_j)` when `a :: g` is (a permutation of) a regular sequence in
a local Noetherian ring. Induction on the number of variables via
`mem_span_C_mul_X_sub_C_of_C_mul_mem`. -/
theorem algebraMap_mem_nonZeroDivisors_quotient_presentationIdeal_fin :
    ∀ (n : ℕ) {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (a : A) (g : Fin n → A) (l : List A),
      l.Perm (a :: List.ofFn g) → RingTheory.Sequence.IsRegular A l →
      algebraMap A (MvPolynomial (Fin n) A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal a g) a ∈
        nonZeroDivisors _ := by
  intro n A _ hloc hnoe a g l hperm hreg
  exact algebraMap_mem_nonZeroDivisors_quotient_presentationIdeal_fin_of_forall_perm
    n a g (fun l' hl' => IsLocalRing.isRegular_of_perm hreg (hperm.trans hl'.symm))

section GlobalPerm

variable [IsNoetherianRing A]

/-- Ring lemma B' for all permutations: on a Noetherian ring, for a list of
elements whose every permutation is a regular sequence and any index `i`,
Hironaka's presentation map `A[U_j | j ≠ i]/(y_i U_j - y_j) → A[I/y_i]` is a
bijection. -/
theorem presentationHom_bijective_of_isRegular_of_forall_perm {r : ℕ} (y : Fin r → A)
    (hyr : ∀ l : List A, l.Perm (List.ofFn y) → RingTheory.Sequence.IsRegular A l) (i : Fin r) :
    Function.Bijective
      (AlgebraicGeometry.affineBlowUpAlgebra.presentationHom (y i)
        (fun j : {j // j ≠ i} => y j.1)
        (I := Ideal.span (Set.range y))
        (fun j => Ideal.subset_span ⟨j.1, rfl⟩)) := by
  classical
  set eFin := Fintype.equivFin {j // j ≠ i} with heFindef
  have hperm_list : (List.ofFn y).Perm
      (y i :: List.ofFn fun k : Fin (Fintype.card {j // j ≠ i}) => y ((eFin.symm k).1)) := by
    rw [List.perm_iff_count]
    intro t
    have hcountcons : ∀ (l : List A) (b : A), List.count t (b :: l) =
        (if b = t then 1 else 0) + List.count t l := by
      intro l b
      by_cases hb : b = t
      · subst hb
        simp [List.count_cons_self, add_comm]
      · simp [hb, List.count_cons_of_ne hb]
    rw [List.count_ofFn, hcountcons, List.count_ofFn]
    have hcard1 : (Finset.univ.filter fun k : Fin (Fintype.card {j // j ≠ i}) =>
          y ((eFin.symm k).1) = t).card =
        (Finset.univ.filter fun j : {j // j ≠ i} => y j.1 = t).card := by
      apply Finset.card_bij (fun k _ => eFin.symm k)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro a _ b _ hab
        exact eFin.symm.injective hab
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨eFin j, by rw [Equiv.symm_apply_apply]; exact hj, Equiv.symm_apply_apply _ _⟩
    rw [hcard1]
    by_cases hit : y i = t
    · have hset : Finset.univ.filter (fun j : Fin r => y j = t) =
          insert i ((Finset.univ.filter fun j : {j // j ≠ i} => y j.1 = t).map
            ⟨Subtype.val, Subtype.val_injective⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨⟨j, hji⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩
        · rintro (rfl | ⟨⟨j', hji⟩, hj', hval⟩)
          · exact hit
          · rw [← hval]
            simpa using hj'
      rw [hset, Finset.card_insert_of_notMem, Finset.card_map, if_pos hit]
      · omega
      · intro h
        obtain ⟨⟨j', hji⟩, -, hval⟩ := Finset.mem_map.mp h
        exact hji hval
    · have hset : Finset.univ.filter (fun j : Fin r => y j = t) =
          (Finset.univ.filter fun j : {j // j ≠ i} => y j.1 = t).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        constructor
        · intro hj
          have hji : j ≠ i := fun h => hit (h ▸ hj)
          exact ⟨j, hji, hj, rfl⟩
        · rintro ⟨j', hji, hj', rfl⟩
          exact hj'
      rw [hset, Finset.card_map]
      simp [hit]
  have hNZDfin : algebraMap A (MvPolynomial (Fin (Fintype.card {j // j ≠ i})) A ⧸
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal (y i)
        (fun k => y ((eFin.symm k).1))) (y i) ∈ nonZeroDivisors _ :=
    algebraMap_mem_nonZeroDivisors_quotient_presentationIdeal_fin_of_forall_perm _ (y i) _
      (fun l hl => hyr l (hl.trans hperm_list.symm))
  have hren : ∀ p : MvPolynomial {j // j ≠ i} A,
      (MvPolynomial.renameEquiv A eFin :
        MvPolynomial {j // j ≠ i} A →+* MvPolynomial (Fin (Fintype.card {j // j ≠ i})) A) p =
        MvPolynomial.rename eFin p :=
    fun p => MvPolynomial.renameEquiv_apply A eFin p
  have hmapI : Ideal.map (MvPolynomial.renameEquiv A eFin :
        MvPolynomial {j // j ≠ i} A →+* MvPolynomial (Fin (Fintype.card {j // j ≠ i})) A)
      (AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal (y i)
        (fun j : {j // j ≠ i} => y j.1)) =
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal (y i)
        (fun k => y ((eFin.symm k).1)) := by
    show Ideal.map _ (Ideal.span (Set.range fun j : {j // j ≠ i} =>
      MvPolynomial.C (y i) * MvPolynomial.X j - MvPolynomial.C (y j.1))) = _
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨eFin j, ?_⟩
      simp only [Function.comp_apply, map_sub, map_mul, hren, MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.symm_apply_apply]
    · rintro ⟨k, rfl⟩
      refine ⟨eFin.symm k, ?_⟩
      simp only [Function.comp_apply, map_sub, map_mul, hren, MvPolynomial.rename_C, MvPolynomial.rename_X, Equiv.apply_symm_apply]
  set eQ := Ideal.quotientEquivAlg _ _
    (MvPolynomial.renameEquiv A eFin) hmapI.symm with heQdef
  have hNZDσ : algebraMap A (MvPolynomial {j // j ≠ i} A ⧸
      AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal (y i)
        (fun j : {j // j ≠ i} => y j.1)) (y i) ∈ nonZeroDivisors _ := by
    have key0 : ∀ w : MvPolynomial {j // j ≠ i} A ⧸
        AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal (y i)
          (fun j : {j // j ≠ i} => y j.1),
        algebraMap A _ (y i) * w = 0 → w = 0 := by
      intro w hw
      have h1 : algebraMap A (MvPolynomial (Fin (Fintype.card {j // j ≠ i})) A ⧸
          AlgebraicGeometry.affineBlowUpAlgebra.presentationIdeal (y i)
            (fun k => y ((eFin.symm k).1))) (y i) * eQ w = 0 := by
        have h2 := congrArg eQ hw
        rw [map_mul, eQ.commutes, map_zero] at h2
        exact h2
      have h2 : eQ w = 0 := (mem_nonZeroDivisors_iff.mp hNZDfin).1 _ h1
      exact eQ.injective (by rw [h2, map_zero])
    rw [mem_nonZeroDivisors_iff]
    exact ⟨key0, fun c hc => key0 c (by rw [mul_comm]; exact hc)⟩
  have hinj : Function.Injective
      (AlgebraicGeometry.affineBlowUpAlgebra.presentationHom (y i)
        (fun j : {j // j ≠ i} => y j.1)
        (I := Ideal.span (Set.range y))
        (fun j => Ideal.subset_span ⟨j.1, rfl⟩)) := by
    intro s t hst
    have hker : AlgebraicGeometry.affineBlowUpAlgebra.presentationHom (y i)
        (fun j : {j // j ≠ i} => y j.1)
        (I := Ideal.span (Set.range y))
        (fun j => Ideal.subset_span ⟨j.1, rfl⟩) (s - t) = 0 := by
      rw [map_sub, hst, sub_self]
    obtain ⟨k, hk⟩ :=
      (AlgebraicGeometry.affineBlowUpAlgebra.presentationHom_apply_eq_zero_iff
        (y i) (fun j : {j // j ≠ i} => y j.1) _ (s - t)).mp hker
    have hst0 : s - t = 0 := (mem_nonZeroDivisors_iff.mp (pow_mem hNZDσ k)).1 _
      (by rw [← map_pow, ← Algebra.smul_def]; exact hk)
    exact sub_eq_zero.mp hst0
  have hIeq : Ideal.span (Set.range y) =
      Ideal.span (insert (y i) (Set.range fun j : {j // j ≠ i} => y j.1)) := by
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · exact Or.inl (by rw [hji])
      · exact Or.inr ⟨⟨j, hji⟩, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j.1, rfl⟩
  exact ⟨hinj, AlgebraicGeometry.affineBlowUpAlgebra.presentationHom_surjective
    _ _ _ hIeq⟩

end GlobalPerm

section LocalRegular

variable [IsLocalRing A] [IsNoetherianRing A]

/-- Ring lemma B': on a local Noetherian ring, for a regular sequence
`y₀, …, y_{r-1}` and any index `i`, Hironaka's presentation map
`A[U_j | j ≠ i]/(y_i U_j - y_j) → A[I/y_i]` is a bijection: its kernel is the
`y_i`-power torsion of the source, which vanishes for a regular sequence
(permuting a regular sequence in a local ring stays regular). -/
theorem presentationHom_bijective_of_isRegular {r : ℕ} (y : Fin r → A)
    (hyr : RingTheory.Sequence.IsRegular A (List.ofFn y)) (i : Fin r) :
    Function.Bijective
      (AlgebraicGeometry.affineBlowUpAlgebra.presentationHom (y i)
        (fun j : {j // j ≠ i} => y j.1)
        (I := Ideal.span (Set.range y))
        (fun j => Ideal.subset_span ⟨j.1, rfl⟩)) :=
  presentationHom_bijective_of_isRegular_of_forall_perm y
    (fun l hl => IsLocalRing.isRegular_of_perm hyr hl.symm) i

end LocalRegular

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
