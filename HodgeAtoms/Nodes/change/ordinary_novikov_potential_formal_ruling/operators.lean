module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR

section Operators

variable {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]

/-- Shift the power index of a loop `ℤ → I → B` up by one. -/
def loopShift (v : ℤ → I → B) : ℤ → I → B := fun n b => v (n - 1) b

/-- The loop `T e_(k,a)` attached to a letter `(k,a)`: its nonnegative part is the unit
column at mode `k`, and its negative mode `-n-1` is the contracted word evaluation with the
dual basis and the sign `(-1)^(n + |c|)`. -/
noncomputable def TLetter (deg : I → ℕ) (D : I → I → B)
    (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t : ℕ ×ₗ I → B) (k : ℕ) (a : I) : ℤ → I → B :=
  fun n b =>
    if 0 ≤ n then
      (if n = (k : ℤ) then (if b = a then (1 : B) else 0) else 0)
    else
      ∑ c : I, D c b *
        (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [toLex (k, a), toLex (((-n - 1).toNat), c)])

/-- `c_x^f = T e_x (-1) f`, the coefficient used in the star identity. -/
noncomputable def letterCoeff (deg : I → ℕ) (D : I → I → B)
    (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t : ℕ ×ₗ I → B) (k : ℕ) (a f : I) : B :=
  TLetter deg D C s K t k a (-1) f

/-- The nonnegative modes of `T e_(k,a)` are the unit column at mode `k`. -/
theorem TLetter_apply_nonneg {deg : I → ℕ} {D : I → I → B}
    {C : List (ℕ ×ₗ I) → B} {s : Finset (ℕ ×ₗ I)} {K : ℕ}
    {t : ℕ ×ₗ I → B} (k : ℕ) (a : I) (n : ℤ) (hn : 0 ≤ n) (b : I) :
    TLetter deg D C s K t k a n b =
      if n = (k : ℤ) then (if b = a then (1 : B) else 0) else 0 := by
  simp [TLetter, hn]

/-- The negative modes of `T e_(k,a)` are the dual-basis contracted word evaluations. -/
theorem TLetter_apply_neg {deg : I → ℕ} {D : I → I → B}
    {C : List (ℕ ×ₗ I) → B} {s : Finset (ℕ ×ₗ I)} {K : ℕ}
    {t : ℕ ×ₗ I → B} (k : ℕ) (a : I) (n : ℤ) (hn : n < 0) (b : I) :
    TLetter deg D C s K t k a n b =
      ∑ c : I, D c b *
        (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [toLex (k, a), toLex (((-n - 1).toNat), c)]) := by
  unfold TLetter
  rw [if_neg (not_le.mpr hn)]

/-- Mode `-(m+1)` of `T e_(k,a)` written with the nonnegative index `m`. -/
theorem TLetter_apply_neg_mode {deg : I → ℕ} {D : I → I → B}
    {C : List (ℕ ×ₗ I) → B} {s : Finset (ℕ ×ₗ I)} {K : ℕ}
    {t : ℕ ×ₗ I → B} (k : ℕ) (a : I) (m : ℕ) (b : I) :
    TLetter deg D C s K t k a (-(m : ℤ) - 1) b =
      ∑ c : I, D c b *
        (((-1 : ℤ) ^ (m + deg c)) •
          wordEval deg C s K t [toLex (k, a), toLex (m, c)]) := by
  rw [TLetter_apply_neg k a (-(m : ℤ) - 1) (by omega) b]
  have htoNat : (-(-(m : ℤ) - 1) - 1).toNat = m := by
    have h : -(-(m : ℤ) - 1) - 1 = (m : ℤ) := by omega
    rw [h, Int.toNat_natCast]
  simp only [htoNat]

/-- The coefficient `c_x^f` is the leading coefficient `lead`. -/
theorem letterCoeff_eq_lead {one : I} {deg : I → ℕ} {g D : I → I → B}
    {C : List (ℕ ×ₗ I) → B} (hC : WordRelations one deg g D C)
    (s : Finset (ℕ ×ₗ I)) (K : ℕ) (t : ℕ ×ₗ I → B) (k : ℕ) (a f : I) :
    letterCoeff deg D C s K t k a f = lead deg D C s K t (toLex (k, a)) f := by
  unfold letterCoeff
  have hneg : (-1 : ℤ) = -(((0 : ℕ)) : ℤ) - 1 := by norm_num
  rw [hneg, TLetter_apply_neg_mode k a 0 f, lead_def]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Nat.cast_zero, zero_add]
  by_cases hD : D c f = 0
  · have hD' : D f c = 0 := by
      have h := hC.symm_D f c
      rw [hD, smul_zero] at h
      exact h
    simp [hD, hD']
  · have hpar := hC.parity_D c f hD
    by_cases hc : Odd (deg c)
    · have hf : Odd (deg f) := hpar.mp hc
      have hsym : D c f = - D f c := by
        rw [hC.symm_D c f]
        simp [hc, hf]
      have hpow : ((-1 : ℤ) ^ deg c) = -1 := Odd.neg_one_pow hc
      rw [hsym, hpow]
      simp only [neg_one_zsmul]
      rw [neg_mul_neg]
    · have hf : ¬ Odd (deg f) := fun hf => hc (hpar.mpr hf)
      have hsym : D c f = D f c := by
        rw [hC.symm_D c f]
        simp [hc, hf]
      have hpow : ((-1 : ℤ) ^ deg c) = 1 :=
        Even.neg_one_pow (Nat.not_odd_iff_even.mp hc)
      rw [hsym, hpow]
      simp

/-- Moving a central dual-basis coefficient and a scalar past a finite sum. -/
theorem sum_central_D_mul_smul {I B : Type*} [Fintype I] [Ring B]
    {D : I → I → B} (hcentral : ∀ a c b, D a c * b = b * D a c)
    (c b : I) (leadVal : I → B) (W : I → B) (r : ℤ) :
    (∑ f : I, leadVal f * (D c b * (r • W f))) =
      D c b * (r • (∑ f : I, leadVal f * W f)) := by
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  calc leadVal f * (D c b * (r • W f))
      = (leadVal f * D c b) * (r • W f) := by rw [mul_assoc]
    _ = (D c b * leadVal f) * (r • W f) := by
          rw [← hcentral c b (leadVal f)]
    _ = D c b * (leadVal f * (r • W f)) := by rw [mul_assoc]
    _ = D c b * (r • (leadVal f * W f)) := by rw [mul_smul_comm]

/-- Moving a minus sign into the exponent of `(-1)` in a scalar action. -/
theorem neg_one_pow_succ_smul_neg {B : Type*} [Ring B] (e : ℕ) (x : B) :
    ((-1 : ℤ) ^ e) • (-x) = ((-1 : ℤ) ^ (e + 1)) • x := by
  calc ((-1 : ℤ) ^ e) • (-x)
      = ((-1 : ℤ) ^ e) • ((-1 : ℤ) • x) := by rw [neg_one_zsmul]
    _ = (((-1 : ℤ) ^ e) * (-1 : ℤ)) • x := by rw [mul_smul]
    _ = ((-1 : ℤ) ^ (e + 1)) • x := by rw [pow_succ]

/-- O1: the loop `T e_(k,a)` satisfies the star identity mode by mode,
`z T e_(k,a) = T e_(k+1,a) + ∑ f, c_(k,a)^f • T e_(0,f)`. -/
theorem loopShift_TLetter {P : ZMod 2 → AddSubgroup B} (hP : IsSuperParity P)
    {one : I} {deg : I → ℕ} {g D : I → I → B}
    {C : List (ℕ ×ₗ I) → B} (hC : WordRelations one deg g D C)
    {s : Finset (ℕ ×ₗ I)} {K : ℕ} {t : ℕ ×ₗ I → B}
    (ht : FinitePoint P deg s K t) (k : ℕ) (a : I) :
    loopShift (TLetter deg D C s K t k a) =
      TLetter deg D C s K t (k + 1) a +
        ∑ f : I, letterCoeff deg D C s K t k a f •
          TLetter deg D C s K t 0 f := by
  funext n b
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hpos : (0 : ℤ) ≤ n
  · by_cases hn0 : n = 0
    · subst n
      have hT1 : TLetter deg D C s K t (k + 1) a 0 b = 0 := by
        rw [TLetter_apply_nonneg (k + 1) a 0 (le_refl 0) b]
        have hne : (0 : ℤ) ≠ (((k + 1 : ℕ)) : ℤ) := by
          have hpos' : (0 : ℤ) < (((k + 1 : ℕ)) : ℤ) := by
            exact_mod_cast Nat.succ_pos k
          omega
        rw [if_neg hne]
      have hT0 : ∀ f : I, TLetter deg D C s K t 0 f 0 b =
          (if b = f then (1 : B) else 0) := by
        intro f
        rw [TLetter_apply_nonneg 0 f 0 (le_refl 0) b]
        simp
      have hL : loopShift (TLetter deg D C s K t k a) 0 b =
          letterCoeff deg D C s K t k a b := by
        simp [loopShift, letterCoeff]
      rw [hL, hT1, zero_add]
      simp_rw [hT0]
      symm
      rw [Finset.sum_eq_single b]
      · simp
      · intro f _ hfb
        have hbf : ¬ b = f := fun h => hfb h.symm
        simp [hbf]
      · intro hmem
        exact absurd (Finset.mem_univ b) hmem
    · have hpos1 : (1 : ℤ) ≤ n := by omega
      have hnm1 : 0 ≤ n - 1 := by omega
      have hT1 : TLetter deg D C s K t (k + 1) a n b =
          if n = (((k + 1 : ℕ)) : ℤ) then (if b = a then (1 : B) else 0) else 0 := by
        rw [TLetter_apply_nonneg (k + 1) a n hpos b]
      have hTk : TLetter deg D C s K t k a (n - 1) b =
          if n - 1 = (k : ℤ) then (if b = a then (1 : B) else 0) else 0 := by
        rw [TLetter_apply_nonneg k a (n - 1) hnm1 b]
      have hsum0 : (∑ f : I, letterCoeff deg D C s K t k a f *
          TLetter deg D C s K t 0 f n b) = 0 := by
        apply Finset.sum_eq_zero
        intro f _
        have hz : TLetter deg D C s K t 0 f n b = 0 := by
          rw [TLetter_apply_nonneg 0 f n hpos b]
          have hne : n ≠ ((0 : ℕ) : ℤ) := by omega
          rw [if_neg hne]
        rw [hz, mul_zero]
      have hL : loopShift (TLetter deg D C s K t k a) n b =
          TLetter deg D C s K t k a (n - 1) b := by
        simp [loopShift]
      rw [hL, hTk, hT1, hsum0, add_zero]
      have hiff : (n - 1 = (k : ℤ)) ↔ (n = (((k + 1 : ℕ)) : ℤ)) := by omega
      by_cases h : n - 1 = (k : ℤ)
      · have h' : n = (((k + 1 : ℕ)) : ℤ) := hiff.mp h
        rw [if_pos h, if_pos h']
      · have h' : n ≠ (((k + 1 : ℕ)) : ℤ) := fun hh => h (hiff.mpr hh)
        rw [if_neg h, if_neg h']
  · have hnneg : n < 0 := by omega
    let m : ℕ := (-n - 1).toNat
    have hm_cast : (m : ℤ) = -n - 1 := by
      have h1 : 0 ≤ -n - 1 := by omega
      simpa [m] using Int.toNat_of_nonneg h1
    have hmn : n = -(m : ℤ) - 1 := by omega
    have hLneg : loopShift (TLetter deg D C s K t k a) n b =
        ∑ c : I, D c b * (((-1 : ℤ) ^ (m + 1 + deg c)) •
          wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)]) := by
      have hnm1 : n - 1 = -(((m + 1 : ℕ)) : ℤ) - 1 := by
        rw [hmn]
        push_cast
        ring
      calc loopShift (TLetter deg D C s K t k a) n b
          = TLetter deg D C s K t k a (n - 1) b := by simp [loopShift]
        _ = TLetter deg D C s K t k a (-(((m + 1 : ℕ)) : ℤ) - 1) b := by rw [hnm1]
        _ = ∑ c : I, D c b * (((-1 : ℤ) ^ (m + 1 + deg c)) •
              wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)]) := by
              rw [TLetter_apply_neg_mode k a (m + 1) b]
    have hA : TLetter deg D C s K t (k + 1) a n b =
        ∑ c : I, D c b * (((-1 : ℤ) ^ (m + deg c)) •
          wordEval deg C s K t [toLex (k + 1, a), toLex (m, c)]) := by
      rw [hmn, TLetter_apply_neg_mode (k + 1) a m b]
    have hB : (∑ f : I, letterCoeff deg D C s K t k a f *
          TLetter deg D C s K t 0 f n b) =
        ∑ c : I, ∑ f : I, letterCoeff deg D C s K t k a f *
          (D c b * (((-1 : ℤ) ^ (m + deg c)) •
            wordEval deg C s K t [toLex (0, f), toLex (m, c)])) := by
      calc (∑ f : I, letterCoeff deg D C s K t k a f *
            TLetter deg D C s K t 0 f n b)
          = ∑ f : I, letterCoeff deg D C s K t k a f *
              (∑ c : I, D c b * (((-1 : ℤ) ^ (m + deg c)) •
                wordEval deg C s K t [toLex (0, f), toLex (m, c)])) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [hmn, TLetter_apply_neg_mode 0 f m b]
        _ = ∑ f : I, ∑ c : I, letterCoeff deg D C s K t k a f *
              (D c b * (((-1 : ℤ) ^ (m + deg c)) •
                wordEval deg C s K t [toLex (0, f), toLex (m, c)])) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ c : I, ∑ f : I, letterCoeff deg D C s K t k a f *
              (D c b * (((-1 : ℤ) ^ (m + deg c)) •
                wordEval deg C s K t [toLex (0, f), toLex (m, c)])) := by
              rw [Finset.sum_comm]
    rw [hLneg, hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlead :
        (∑ f : I, letterCoeff deg D C s K t k a f *
            (D c b * (((-1 : ℤ) ^ (m + deg c)) •
              wordEval deg C s K t [toLex (0, f), toLex (m, c)])))
        = ∑ f : I, lead deg D C s K t (toLex (k, a)) f *
            (D c b * (((-1 : ℤ) ^ (m + deg c)) •
              wordEval deg C s K t [toLex (0, f), toLex (m, c)])) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [letterCoeff_eq_lead hC s K t k a f]
    rw [hlead]
    rw [sum_central_D_mul_smul hC.central_D c b
      (fun f => lead deg D C s K t (toLex (k, a)) f)
      (fun f => wordEval deg C s K t [toLex (0, f), toLex (m, c)])
      ((-1 : ℤ) ^ (m + deg c))]
    rw [← mul_add, ← smul_add]
    have hcomb : wordEval deg C s K t [toLex (k + 1, a), toLex (m, c)] +
        ∑ f : I, lead deg D C s K t (toLex (k, a)) f *
          wordEval deg C s K t [toLex (0, f), toLex (m, c)] =
        - wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)] := by
      have hstar := wordEval_star (hP := hP) (hC := hC) (ht := ht) k m a c
      have h0 : wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)] +
          (wordEval deg C s K t [toLex (k + 1, a), toLex (m, c)] +
            ∑ f : I, lead deg D C s K t (toLex (k, a)) f *
              wordEval deg C s K t [toLex (0, f), toLex (m, c)]) = 0 := by
        rw [← add_assoc, hstar, neg_add_cancel]
      exact eq_neg_of_add_eq_zero_right h0
    rw [hcomb]
    have hexp : m + 1 + deg c = (m + deg c) + 1 := by omega
    have hsc : ((-1 : ℤ) ^ (m + 1 + deg c)) •
          wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)] =
        ((-1 : ℤ) ^ (m + deg c)) •
          (- wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)]) := by
      rw [hexp]
      exact (neg_one_pow_succ_smul_neg (m + deg c)
        (wordEval deg C s K t [toLex (k, a), toLex (m + 1, c)])).symm
    rw [hsc]

end Operators

end HodgeAtoms.FormalRuling
