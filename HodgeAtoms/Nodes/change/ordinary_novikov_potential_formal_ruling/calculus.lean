module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.words
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

public section

open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR

section Helpers

/-- A word sum whose words have length at least `K` vanishes by the nilpotence of `t`. -/
theorem wordSum_eq_zero_of_nil {Λ S : Type*} [Fintype Λ] [Ring S] [Algebra ℂ S]
    (dg : Λ → ℤ) (val : Λ → ℕ ×ₗ I) (t : ℕ ×ₗ I → S) {K : ℕ}
    (hnil : ∀ l : List (ℕ ×ₗ I), K ≤ l.length → (l.map t).prod = 0)
    (n : ℕ) (hn : K ≤ n) (f : (Fin n → Λ) → S) :
    wordSum dg n f (fun l => t (val l)) = 0 := by
  rw [wordSum_def]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [wordProd_def]
  have hprod : (List.ofFn fun i : Fin n => t (val (w i))).prod = 0 := by
    have h := hnil (List.ofFn fun i : Fin n => val (w i)) (by simpa using hn)
    rw [List.map_ofFn] at h
    exact h
  rw [show (List.ofFn fun i : Fin n => ((fun l => t (val l)) ∘ w) i) =
      List.ofFn (fun i : Fin n => t (val (w i))) from rfl, hprod, smul_zero, zero_mul]

/-- The `dilaton` relation at the level of a single word sum. -/
theorem wordSum_dilaton_step {I B : Type*} [Fintype I] [LinearOrder I] [Ring B]
    [Algebra ℂ B] {one : I} {deg : I → ℕ} {g D : I → I → B} {C : List (ℕ ×ₗ I) → B}
    (hC : WordRelations one deg g D C) (s : Finset (ℕ ×ₗ I)) (t : ℕ ×ₗ I → B)
    (j : ℕ ×ₗ I) (m : ℕ) :
    wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) m
        (fun w => C (List.ofFn (fun i => (w i).1) ++ [toLex (1, one), j]))
        (fun l => t l.1)
      = (1 - (m : ℤ)) •
        wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) m
          (fun w => C (List.ofFn (fun i => (w i).1) ++ [j]))
          (fun l => t l.1) := by
  classical
  rw [wordSum_def, wordSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hy : ¬ Odd (letterDeg deg (toLex (1, one))) := by
    rw [letterDeg_toLex, hC.deg_one]
    decide
  have h1 := C_append_even_cons (d := letterDeg deg) (C := C) hC.symm
    (y := toLex (1, one)) hy (List.ofFn (fun i => (w i).1)) [j]
  have h2 := hC.dilaton (List.ofFn (fun i => (w i).1) ++ [j])
  have hlen : (List.ofFn (fun i => (w i).1) ++ [j]).length = m + 1 := by simp
  rw [h1, List.cons_append, h2, hlen]
  have hsc : (2 : ℤ) - ((m + 1 : ℕ) : ℤ) = 1 - (m : ℤ) := by omega
  rw [hsc, mul_smul_comm]

/-- A word product is zero if one of its letters has value zero. -/
theorem wordProd_eq_zero_of_exists_eq_zero {Λ S : Type*} [Fintype Λ] [Ring S]
    {dg : Λ → ℤ} (t : Λ → S) {m : ℕ} (w : Fin m → Λ)
    (h : ∃ i, t (w i) = 0) : wordProd (dg ∘ w) (t ∘ w) = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [wordProd_def]
  have hmem : (0 : S) ∈ List.ofFn (fun j : Fin m => t (w j)) := by
    rw [List.mem_ofFn]
    exact ⟨i, hi⟩
  have hprod : (List.ofFn (fun j : Fin m => t (w j))).prod = 0 := List.prod_eq_zero hmem
  rw [show (List.ofFn fun j : Fin m => (t ∘ w) j) =
      List.ofFn (fun j : Fin m => t (w j)) from rfl, hprod, smul_zero]

/-- `List.ofFn` commutes with updating one position. -/
theorem ofFn_update_eq_set {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) (a : α) :
    List.ofFn (Function.update f i a) = (List.ofFn f).set i.val a := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rw [List.getElem_ofFn]
    by_cases hji : j = i.val
    · subst j
      have hidx : (⟨i.val, by simpa using hj1⟩ : Fin m) = i := Fin.ext rfl
      rw [hidx, Function.update_self]
      exact (List.getElem_set_self (l := List.ofFn f) (a := a)
        (by simpa using hj2)).symm
    · have hjne : (⟨j, by simpa using hj1⟩ : Fin m) ≠ i := by
        intro h
        exact hji (congrArg Fin.val h)
      rw [Function.update_of_ne hjne]
      have h2 := List.getElem_set_of_ne (l := List.ofFn f) (i := i.val) (j := j)
          (Ne.symm hji) a (by simpa using hj2)
      rw [h2]
      rw [List.getElem_ofFn]

/-- Converting a sum over a subtype finite type to a finset sum. -/
theorem sum_subtype_finset {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (∑ x : ↥s, f x.1) = ∑ x ∈ s, f x := by
  exact (Finset.sum_subtype s (fun x => Iff.rfl) f).symm

/-- Splitting the string-relation sum over the positions of `zs ++ u`. -/
theorem sum_fin_get_set_append {α M : Type*} [AddCommMonoid M]
    (low : α → α) (p : α → Prop) [DecidablePred p] (C : List α → M)
    (zs u : List α) :
    (∑ r : Fin (zs ++ u).length,
       (if p ((zs ++ u).get r) then 0 else C ((zs ++ u).set r.val (low ((zs ++ u).get r)))))
    = (∑ i : Fin zs.length,
       (if p (zs.get i) then 0 else C ((zs.set i.val (low (zs.get i))) ++ u)))
      + (∑ r : Fin u.length,
       (if p (u.get r) then 0 else C (zs ++ (u.set r.val (low (u.get r)))))) := by
  classical
  set N := (zs ++ u).length with hN
  let f : ℕ → M := fun n =>
    if h : n < N then
      (if p ((zs ++ u)[n]) then 0 else C ((zs ++ u).set n (low ((zs ++ u)[n]))))
    else 0
  have hF : ∀ r : Fin (zs ++ u).length,
      (if p ((zs ++ u).get r) then 0 else C ((zs ++ u).set r.val (low ((zs ++ u).get r))))
        = f r.val := by
    intro r
    have hrN : r.val < N := by rw [hN]; exact r.isLt
    simp only [f, dif_pos hrN, List.get_eq_getElem]
  have hL0 : (∑ r : Fin (zs ++ u).length,
       (if p ((zs ++ u).get r) then 0 else C ((zs ++ u).set r.val (low ((zs ++ u).get r)))))
      = ∑ n ∈ Finset.range (zs ++ u).length, f n := by
    have h := Fin.sum_univ_eq_sum_range f ((zs ++ u).length)
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => hF r
  have hL : (∑ r : Fin (zs ++ u).length,
       (if p ((zs ++ u).get r) then 0 else C ((zs ++ u).set r.val (low ((zs ++ u).get r)))))
      = ∑ n ∈ Finset.range N, f n := by
    rw [hL0, ← hN]
  have hZ : (∑ i : Fin zs.length,
       (if p (zs.get i) then 0 else C ((zs.set i.val (low (zs.get i))) ++ u)))
      = ∑ n ∈ Finset.range zs.length, f n := by
    let g : ℕ → M := fun n =>
      if h : n < zs.length then
        (if p (zs[n]) then 0 else C ((zs.set n (low (zs[n]))) ++ u)) else 0
    have hG : ∀ i : Fin zs.length,
        (if p (zs.get i) then 0 else C ((zs.set i.val (low (zs.get i))) ++ u)) = g i.val := by
      intro i
      have hi : i.val < zs.length := i.isLt
      simp only [g, dif_pos hi, List.get_eq_getElem]
    have h0 : (∑ i : Fin zs.length,
        (if p (zs.get i) then 0 else C ((zs.set i.val (low (zs.get i))) ++ u)))
        = ∑ n ∈ Finset.range zs.length, g n := by
      have h := Fin.sum_univ_eq_sum_range g zs.length
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => hG i
    rw [h0]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnz : n < zs.length := Finset.mem_range.mp hn
    have hnN : n < N := by
      rw [hN, List.length_append]
      omega
    simp only [f, g, dif_pos hnz, dif_pos hnN, List.get_eq_getElem]
    rw [List.getElem_append_left hnz, List.set_append, if_pos hnz]
  have hU : (∑ r : Fin u.length,
       (if p (u.get r) then 0 else C (zs ++ (u.set r.val (low (u.get r))))))
      = ∑ n ∈ Finset.range u.length, f (zs.length + n) := by
    let g : ℕ → M := fun n =>
      if h : n < u.length then
        (if p (u[n]) then 0 else C (zs ++ (u.set n (low (u[n]))))) else 0
    have hG : ∀ i : Fin u.length,
        (if p (u.get i) then 0 else C (zs ++ (u.set i.val (low (u.get i))))) = g i.val := by
      intro i
      have hi : i.val < u.length := i.isLt
      simp only [g, dif_pos hi, List.get_eq_getElem]
    have h0 : (∑ i : Fin u.length,
        (if p (u.get i) then 0 else C (zs ++ (u.set i.val (low (u.get i))))))
        = ∑ n ∈ Finset.range u.length, g n := by
      have h := Fin.sum_univ_eq_sum_range g u.length
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => hG i
    rw [h0]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnu : n < u.length := Finset.mem_range.mp hn
    have hnN : zs.length + n < N := by
      rw [hN, List.length_append]
      omega
    have hge : zs.length ≤ zs.length + n := Nat.le_add_right _ _
    have hlt : ¬ zs.length + n < zs.length := by omega
    have hsub : zs.length + n - zs.length = n := by omega
    have hget : (zs ++ u)[zs.length + n] = u[n] := by
      rw [List.getElem_append_right hge]
      simp [hsub]
    simp only [f, g, dif_pos hnu, dif_pos hnN]
    simp [hget, List.set_append, hlt, hsub]
  calc (∑ r : Fin (zs ++ u).length, _)
      = ∑ n ∈ Finset.range N, f n := hL
    _ = ∑ n ∈ Finset.range (zs.length + u.length), f n := by
          rw [hN, List.length_append]
    _ = (∑ n ∈ Finset.range zs.length, f n) +
          (∑ n ∈ Finset.range u.length, f (zs.length + n)) :=
          Finset.sum_range_add f zs.length u.length
    _ = (∑ i : Fin zs.length, _) + (∑ r : Fin u.length, _) := by
          rw [← hZ, ← hU]

/-- Splitting the string-relation sum for `List.ofFn f ++ u`. -/
theorem sum_fin_get_set_append_ofFn {α M : Type*} [AddCommMonoid M]
    (low : α → α) (p : α → Prop) [DecidablePred p] (C : List α → M)
    {m : ℕ} (f : Fin m → α) (u : List α) :
    (∑ r : Fin ((List.ofFn f ++ u).length),
       (if p ((List.ofFn f ++ u).get r) then 0 else
         C ((List.ofFn f ++ u).set r.val (low ((List.ofFn f ++ u).get r)))))
    = (∑ i : Fin m,
       (if p (f i) then 0 else C ((List.ofFn f).set i.val (low (f i)) ++ u)))
      + (∑ r : Fin u.length,
       (if p (u.get r) then 0 else C (List.ofFn f ++ (u.set r.val (low (u.get r)))))) := by
  have h := sum_fin_get_set_append (low := low) (p := p) C (List.ofFn f) u
  rw [h]
  congr 1
  · refine Fintype.sum_equiv (finCongr (List.length_ofFn (f := f))) _ _ fun x => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl

/-- Adding a fixed integer preserves an equivalence of oddness. -/
theorem odd_add_iff_of_odd_iff {a b c : ℤ} (h : Odd b ↔ Odd c) :
    Odd (a + b) ↔ Odd (a + c) := by
  have hmod : b % 2 = c % 2 := by
    by_cases hb : Odd b
    · exact (Int.odd_iff.mp hb).trans (Int.odd_iff.mp (h.mp hb)).symm
    · have hc : ¬ Odd c := fun hc => hb (h.mpr hc)
      exact (Int.not_odd_iff.mp hb).trans (Int.not_odd_iff.mp hc).symm
  simp [Int.odd_iff, Int.add_emod, hmod]

/-- Reordering a fourfold finset sum. -/
theorem sum_four_comm_finset {α β γ δ M : Type*} [AddCommMonoid M]
    (sa : Finset α) (sb : Finset β) (sc : Finset γ) (sd : Finset δ)
    (F : α → β → γ → δ → M) :
    (∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, F a b c d) =
    ∑ c ∈ sc, ∑ d ∈ sd, ∑ b ∈ sb, ∑ a ∈ sa, F a b c d := by
  calc (∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, F a b c d)
      = ∑ b ∈ sb, ∑ a ∈ sa, ∑ c ∈ sc, ∑ d ∈ sd, F a b c d := Finset.sum_comm
    _ = ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, ∑ a ∈ sa, F a b c d := by
        refine Finset.sum_congr rfl fun b _ => ?_
        calc (∑ a ∈ sa, ∑ c ∈ sc, ∑ d ∈ sd, F a b c d)
            = ∑ c ∈ sc, ∑ a ∈ sa, ∑ d ∈ sd, F a b c d := Finset.sum_comm
          _ = ∑ c ∈ sc, ∑ d ∈ sd, ∑ a ∈ sa, F a b c d := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c ∈ sc, ∑ b ∈ sb, ∑ d ∈ sd, ∑ a ∈ sa, F a b c d := Finset.sum_comm
    _ = ∑ c ∈ sc, ∑ d ∈ sd, ∑ b ∈ sb, ∑ a ∈ sa, F a b c d := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- Moving two central factors past a product and combining. -/
theorem rearrange_central {S : Type*} [Ring S] (wI wJ c1 D c2 : S)
    (hc1 : ∀ z, c1 * z = z * c1) (hD : ∀ z, D * z = z * D) :
    (wI * wJ) * (c1 * D * c2) = (wI * c1) * D * (wJ * c2) := by
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc wJ c1 (D * c2), ← hc1 wJ, mul_assoc c1 wJ (D * c2),
    ← mul_assoc wJ D c2, ← hD wJ, mul_assoc D wJ c2]

/-- A list-pattern match on two entries vanishes when the list length is not two. -/
theorem pairMatch_eq_zero_of_length_ne_two {α M : Type*} [Zero M] (F : α → α → M) {L : List α}
    (h : L.length ≠ 2) :
    (match L with
      | [x, y] => F x y
      | _ => (0 : M)) = 0 := by
  cases L with
  | nil => rfl
  | cons a L1 =>
    cases L1 with
    | nil => rfl
    | cons b L2 =>
      cases L2 with
      | nil => exact absurd (by simp) h
      | cons c L3 => rfl

end Helpers

section Calculus

variable {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]
  {P : ZMod 2 → AddSubgroup B} (hP : IsSuperParity P)
  {one : I} {deg : I → ℕ} {g D : I → I → B} {C : List (ℕ ×ₗ I) → B}
  (hC : WordRelations one deg g D C) {s : Finset (ℕ ×ₗ I)} {K : ℕ} {t : ℕ ×ₗ I → B}
  (ht : FinitePoint P deg s K t)
include hP hC ht

theorem wordEval_dilaton (j : ℕ ×ₗ I) : wordEval deg C s K t [j] =
    wordEval deg C s K t [toLex (1, one), j] + ∑ x ∈ s, t x * wordEval deg C s K t [x, j] := by
  classical
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let tS : ↥s → B := fun l => t l.1
  let Fj : ∀ m : ℕ, (Fin m → ↥s) → B :=
    fun _ w => C (List.ofFn (fun i => (w i).1) ++ [j])
  let Fy : ∀ m : ℕ, (Fin m → ↥s) → B :=
    fun _ w => C (List.ofFn (fun i => (w i).1) ++ [toLex (1, one), j])
  have hEj : wordEval deg C s K t [j] = wordSeries dg K Fj tS := by
    simp [wordEval_def, dg, tS, Fj]
  have hEy : wordEval deg C s K t [toLex (1, one), j] = wordSeries dg K Fy tS := by
    simp [wordEval_def, dg, tS, Fy]
  have hFy : ∀ m : ℕ, wordSum dg m (Fy m) tS =
      (1 - (m : ℂ)) • wordSum dg m (Fj m) tS := by
    intro m
    have h := wordSum_dilaton_step (C := C) hC s t j m
    rw [h, ← Int.cast_smul_eq_zsmul (R := ℂ) (1 - (m : ℤ))]
    congr 1
    push_cast
    ring
  have hsplit : wordSeries dg K Fj tS = wordSeries dg K Fy tS +
      ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ((m : ℂ) • wordSum dg m (Fj m) tS) := by
    rw [wordSeries_def, wordSeries_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hFy m, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have hInsert : wordSeriesInsert dg K Fj tS tS =
      ∑ x ∈ s, t x * wordEval deg C s K t (x :: [j]) := by
    have h := wordSeriesInsert_eq_wordEval (deg := deg) (C := C) hC.symm s K t t [j]
    simpa [dg, tS, Fj] using h
  have hInsert2 : wordSeriesInsert dg K Fj tS tS =
      ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        wordSum dg (m + 1) (Fj (m + 1)) tS := by
    rw [wordSeriesInsert_def]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact wordSumInsert_self_eq_wordSum dg m (Fj (m + 1)) tS
  let W : ℕ → B := fun n => wordSum dg n (Fj n) tS
  have hshiftSum :
      (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • ((m : ℂ) • W m))
        = ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • W (m + 1) := by
    rw [Finset.sum_range_succ' (fun m => ((m.factorial : ℂ)⁻¹) • ((m : ℂ) • W m))]
    simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero]
    rw [Finset.sum_range_succ (fun m => ((m.factorial : ℂ)⁻¹) • W (m + 1)) K]
    have hzero : W (K + 1) = 0 :=
      wordSum_eq_zero_of_nil (dg := dg) (val := fun l : ↥s => l.1) (t := t) (K := K)
        ht.nil (K + 1) (by omega) (Fj (K + 1))
    rw [hzero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hfac : (((n + 1).factorial : ℂ)⁻¹) * ((n + 1 : ℕ) : ℂ) = ((n.factorial : ℂ)⁻¹) := by
      rw [Nat.factorial_succ]
      push_cast
      have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    rw [smul_smul, hfac]
  calc wordEval deg C s K t [j]
      = wordSeries dg K Fj tS := hEj
    _ = wordSeries dg K Fy tS +
          ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
            ((m : ℂ) • wordSum dg m (Fj m) tS) := hsplit
    _ = wordSeries dg K Fy tS +
          ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
            wordSum dg (m + 1) (Fj (m + 1)) tS := by
          rw [hshiftSum]
    _ = wordEval deg C s K t [toLex (1, one), j] +
          wordSeriesInsert dg K Fj tS tS := by rw [hEy, hInsert2]
    _ = wordEval deg C s K t [toLex (1, one), j] +
          ∑ x ∈ s, t x * wordEval deg C s K t [x, j] := by rw [hInsert]

/-- The lowered-letter term of the string relation equals the insertion of `t` at lowered
letters. -/
theorem wordEval_lower_shift (u : List (ℕ ×ₗ I)) :
    (∑ x ∈ s, (if (ofLex x).1 = 0 then 0 else
      t x * wordEval deg C s K t (lower x :: u)))
    = ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ w : Fin m → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            ∑ i : Fin m,
              (if (ofLex ((w i).1)).1 = 0 then 0 else
                C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u)) := by
  classical
  let s' : Finset (ℕ ×ₗ I) := s ∪ s.image lower
  have hs' : s ⊆ s' := Finset.subset_union_left
  have hlower_mem : ∀ x ∈ s, lower x ∈ s' := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have ht' : FinitePoint P deg s' K t :=
    { supp := fun x hx => ht.supp x (fun h => hx (hs' h))
      mem := ht.mem
      nil := ht.nil }
  let dg' : ↥s' → ℤ := fun l => letterDeg deg l.1
  let tS' : ↥s' → B := fun l => t l.1
  let Mf : (ℕ ×ₗ I) → (ℕ ×ₗ I) → B := fun a b =>
    if (ofLex b).1 ≠ 0 ∧ lower b = a then 1 else 0
  let M : ↥s' → ↥s' → B := fun a b => Mf a.1 b.1
  let vF : (ℕ ×ₗ I) → B := fun a => ∑ b : ↥s', Mf a b.1 * t b.1
  let v : ↥s' → B := fun a => vF a.1
  have hMcentral : ∀ a b (z : B), M a b * z = z * M a b := by
    intro a b z
    by_cases h : (ofLex b.1).1 ≠ 0 ∧ lower b.1 = a.1
    · simp [M, Mf, h]
    · simp [M, Mf, h]
  have hMp : ∀ a b, M a b ≠ 0 → (Odd (dg' a) ↔ Odd (dg' b)) := by
    intro a b hne
    have hc : (ofLex b.1).1 ≠ 0 ∧ lower b.1 = a.1 := by
      by_contra h
      exact hne (by simp [M, Mf, h])
    have hdeg : dg' b = dg' a := by
      show letterDeg deg b.1 = letterDeg deg a.1
      rw [show a.1 = lower b.1 from hc.2.symm, letterDeg_lower]
    rw [hdeg]
  have hMt : ∀ a : ↥s', v a ∈ P (dg' a) := by
    intro a
    have hv : v a = ∑ b : ↥s', M a b * tS' b := rfl
    rw [hv]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    by_cases hc : (ofLex b.1).1 ≠ 0 ∧ lower b.1 = a.1
    · have hdb : dg' b = dg' a := by
        show letterDeg deg b.1 = letterDeg deg a.1
        rw [show a.1 = lower b.1 from hc.2.symm, letterDeg_lower]
      have hM1 : M a b = 1 := by simp [M, Mf, hc]
      have hdeg : letterDeg deg b.1 = letterDeg deg a.1 := hdb
      have hmem : tS' b ∈ P (dg' a) := by
        have h := ht'.mem b
        dsimp only [tS', dg'] at h ⊢
        rwa [hdeg] at h
      rw [hM1, one_mul]
      exact hmem
    · have hM0 : M a b = 0 := by simp [M, Mf, hc]
      rw [hM0, zero_mul]
      exact (P (dg' a)).zero_mem
  let fS : ∀ m : ℕ, (Fin m → ↥s') → B :=
    fun _ w => C (List.ofFn (fun i => (w i).1) ++ u)
  have hf : ∀ m : ℕ, IsSuperSymmetric dg' (fS m) := by
    intro m
    simpa [dg', fS] using isSuperSymmetric_ofFn (d := letterDeg deg) (C := C) hC.symm
      (val := fun l : ↥s' => l.1) (u := u) (m := m)
  -- the main inner-slot equality
  have hinnerSlot_eq : ∀ (n : ℕ) (w' : Fin (n + 1) → ↥s')
      (hall : ∀ i, (w' i).1 ∈ s) (i : Fin (n + 1)),
      (if (ofLex ((w' i).1)).1 = 0 then 0 else
        C ((List.ofFn (fun j => (w' j).1)).set i.val (lower ((w' i).1)) ++ u))
      = ∑ a : ↥s', M a (w' i) * fS (n + 1) (Function.update w' i a) := by
    intro n w' hall i
    by_cases hp : (ofLex ((w' i).1)).1 = 0
    · rw [if_pos hp]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hM0 : M a (w' i) = 0 := by simp [M, Mf, hp]
      rw [hM0, zero_mul]
    · rw [if_neg hp]
      let x0 : ↥s' := ⟨lower ((w' i).1), hlower_mem _ (hall i)⟩
      rw [Finset.sum_eq_single x0]
      · have hM1 : M x0 (w' i) = 1 := by simp [M, Mf, x0, hp]
        rw [hM1, one_mul]
        have hfun : (fun j => (Function.update w' i x0 j).1) =
            Function.update (fun j => (w' j).1) i x0.1 := by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        have hlist : List.ofFn (fun j => (Function.update w' i x0 j).1) =
            (List.ofFn (fun j => (w' j).1)).set i.val (lower ((w' i).1)) := by
          rw [hfun, ofFn_update_eq_set]
        dsimp only [fS]
        rw [hlist]
      · intro a _ ha
        have hM0 : M a (w' i) = 0 := by
          by_contra hne
          have hc : (ofLex (w' i).1).1 ≠ 0 ∧ lower (w' i).1 = a.1 := by
            by_contra h
            exact hne (by simp [M, Mf, h])
          apply ha
          apply Subtype.ext
          exact hc.2.symm
        rw [hM0, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ x0) h
  have hnil' : ∀ l : List ↥s', K ≤ l.length → (l.map tS').prod = 0 := by
    intro l hl
    have h := ht'.nil (l.map (fun x : ↥s' => x.1)) (by simpa using hl)
    simpa [List.map_map, tS', Function.comp_def] using h
  have htS'mem : ∀ l : ↥s', tS' l ∈ P (dg' l) := by
    intro l
    dsimp only [tS', dg']
    exact ht'.mem l
  have hinner_eq : ∀ n : ℕ,
      (∑ w : Fin (n + 1) → ↥s,
        wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) *
          ∑ i : Fin (n + 1),
            (if (ofLex ((w i).1)).1 = 0 then 0 else
              C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u)))
      = (n + 1) • wordSumInsert dg' n (fS (n + 1)) tS' v := by
    intro n
    let emb : (Fin (n + 1) → ↥s) → (Fin (n + 1) → ↥s') :=
      fun w i => ⟨(w i).1, hs' (w i).2⟩
    have hemb : Function.Injective emb := by
      intro a b hab
      funext i
      apply Subtype.ext
      exact congrArg (fun f => (f i).1) hab
    have htoS' :
        (∑ w : Fin (n + 1) → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            ∑ i : Fin (n + 1),
              (if (ofLex ((w i).1)).1 = 0 then 0 else
                C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u)))
        = ∑ w' : Fin (n + 1) → ↥s',
          wordProd (dg' ∘ w') (tS' ∘ w') *
            ∑ i : Fin (n + 1),
              (if (ofLex ((w' i).1)).1 = 0 then 0 else
                C ((List.ofFn (fun j => (w' j).1)).set i.val (lower ((w' i).1)) ++ u)) := by
      refine Fintype.sum_of_injective emb hemb _ _ ?_ ?_
      · intro w' hw'
        by_contra hne
        apply hw'
        have hall : ∀ i, (w' i).1 ∈ s := by
          intro i
          by_contra hi
          have hti : tS' (w' i) = 0 := ht.supp ((w' i).1) hi
          have hwp : wordProd (dg' ∘ w') (tS' ∘ w') = 0 :=
            wordProd_eq_zero_of_exists_eq_zero (dg := dg') tS' w' ⟨i, hti⟩
          apply hne
          rw [hwp, zero_mul]
        let w : Fin (n + 1) → ↥s := fun i => ⟨(w' i).1, hall i⟩
        refine ⟨w, ?_⟩
        funext i
        apply Subtype.ext
        rfl
      · intro w
        rfl
    have hstepSlot :
        (∑ w' : Fin (n + 1) → ↥s',
          wordProd (dg' ∘ w') (tS' ∘ w') *
            ∑ i : Fin (n + 1),
              (if (ofLex ((w' i).1)).1 = 0 then 0 else
                C ((List.ofFn (fun j => (w' j).1)).set i.val (lower ((w' i).1)) ++ u)))
        = ∑ i : Fin (n + 1), ∑ w' : Fin (n + 1) → ↥s',
            wordProd (dg' ∘ w') (tS' ∘ w') *
              ∑ a : ↥s', M a (w' i) * fS (n + 1) (Function.update w' i a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [← Finset.mul_sum]
      by_cases hall : ∀ k, (w' k).1 ∈ s
      · congr 1
        exact hinnerSlot_eq n w' hall i
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        have hti : tS' (w' k) = 0 := ht.supp ((w' k).1) hk
        have hwp : wordProd (dg' ∘ w') (tS' ∘ w') = 0 :=
          wordProd_eq_zero_of_exists_eq_zero (dg := dg') tS' w' ⟨k, hti⟩
        rw [hwp, zero_mul, zero_mul]
    calc (∑ w : Fin (n + 1) → ↥s, _)
        = ∑ w' : Fin (n + 1) → ↥s', _ := htoS'
      _ = ∑ i : Fin (n + 1), ∑ w' : Fin (n + 1) → ↥s',
            wordProd (dg' ∘ w') (tS' ∘ w') *
              ∑ a : ↥s', M a (w' i) * fS (n + 1) (Function.update w' i a) := hstepSlot
      _ = ∑ i : Fin (n + 1), wordSumInsert dg' n (fS (n + 1)) tS' v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact sum_slot_matrix (P := P) hP (fS (n + 1)) (hf (n + 1)) tS'
            htS'mem M hMcentral hMp hMt i
      _ = (n + 1) • wordSumInsert dg' n (fS (n + 1)) tS' v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  let inner : ℕ → B := fun m =>
    ∑ w : Fin m → ↥s,
      wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
          ((fun l : ↥s => t l.1) ∘ w) *
        ∑ i : Fin m,
          (if (ofLex ((w i).1)).1 = 0 then 0 else
            C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u))
  have hinner0 : inner 0 = 0 := by
    simp [inner]
  have hfac : ∀ n : ℕ, (((n + 1).factorial : ℂ)⁻¹) * ((n + 1 : ℕ) : ℂ) = ((n.factorial : ℂ)⁻¹) := by
    intro n
    rw [Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hsumR : (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) • inner m)
      = wordSeriesInsert dg' K fS tS' v := by
    rw [Finset.sum_range_succ' (fun m => ((m.factorial : ℂ)⁻¹) • inner m)]
    rw [hinner0, smul_zero, add_zero]
    rw [wordSeriesInsert_def]
    rw [Finset.sum_range_succ (fun n => ((n.factorial : ℂ)⁻¹) •
      wordSumInsert dg' n (fS (n + 1)) tS' v)]
    have hlast : wordSumInsert dg' K (fS (K + 1)) tS' v = 0 := by
      simpa using wordSumInsert_eq_zero (dg := dg') K tS' hnil' K le_rfl (fS (K + 1)) v
    rw [hlast, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [inner]
    rw [hinner_eq n, ← Nat.cast_smul_eq_nsmul ℂ (n + 1) (wordSumInsert dg' n (fS (n + 1)) tS' v)]
    rw [smul_smul, hfac n]
  have hInsert : wordSeriesInsert dg' K fS tS' v =
      ∑ x ∈ s', vF x * wordEval deg C s' K t (x :: u) := by
    have h := wordSeriesInsert_eq_wordEval (deg := deg) (C := C) hC.symm s' K t vF u
    -- h uses f (fun _ w => ...) matching fS
    simpa [dg', tS', fS] using h
  have hmono : ∀ w : List (ℕ ×ₗ I),
      wordEval deg C s' K t w = wordEval deg C s K t w := fun w =>
    (wordEval_mono (deg := deg) (C := C) hs' K ht.supp w).symm
  have hvF_finset : ∀ a : ℕ ×ₗ I, vF a = ∑ b ∈ s', Mf a b * t b := by
    intro a
    have h := sum_subtype_finset s' (fun b : ℕ ×ₗ I => Mf a b * t b)
    simpa [vF] using h
  have hinner_b : ∀ b ∈ s',
      (∑ a ∈ s', Mf a b * t b * wordEval deg C s' K t (a :: u))
      = if (ofLex b).1 = 0 then 0 else
          (if lower b ∈ s' then t b * wordEval deg C s' K t (lower b :: u) else 0) := by
    intro b _
    by_cases hb : (ofLex b).1 = 0
    · rw [if_pos hb]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : Mf a b = 0 := by simp [Mf, hb]
      rw [this, zero_mul, zero_mul]
    · rw [if_neg hb]
      by_cases hmem : lower b ∈ s'
      · rw [if_pos hmem]
        rw [Finset.sum_eq_single (lower b)]
        · have hM1 : Mf (lower b) b = 1 := by simp [Mf, hb]
          rw [hM1, one_mul]
        · intro a _ ha
          have hM0 : Mf a b = 0 := by
            by_contra hne
            have hc : (ofLex b).1 ≠ 0 ∧ lower b = a := by
              by_contra h
              exact hne (by simp [Mf, h])
            exact ha hc.2.symm
          rw [hM0, zero_mul, zero_mul]
        · intro h
          exact absurd hmem h
      · rw [if_neg hmem]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hM0 : Mf a b = 0 := by
          by_contra hne
          have hc : (ofLex b).1 ≠ 0 ∧ lower b = a := by
            by_contra h
            exact hne (by simp [Mf, h])
          exact hmem (hc.2 ▸ ‹a ∈ s'›)
        rw [hM0, zero_mul, zero_mul]
  have hsumS' :
      (∑ x ∈ s', vF x * wordEval deg C s' K t (x :: u))
      = ∑ b ∈ s', (if (ofLex b).1 = 0 then 0 else
          (if lower b ∈ s' then t b * wordEval deg C s' K t (lower b :: u) else 0)) := by
    simp_rw [hvF_finset]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => hinner_b b hb
  have hreduce :
      (∑ b ∈ s', (if (ofLex b).1 = 0 then 0 else
          (if lower b ∈ s' then t b * wordEval deg C s' K t (lower b :: u) else 0)))
      = ∑ x ∈ s, (if (ofLex x).1 = 0 then 0 else
          t x * wordEval deg C s K t (lower x :: u)) := by
    rw [← Finset.sum_subset hs' (s₁ := s) (s₂ := s') (f := fun b =>
      if (ofLex b).1 = 0 then 0 else
        (if lower b ∈ s' then t b * wordEval deg C s' K t (lower b :: u) else 0)) ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hx0 : (ofLex x).1 = 0
      · simp [hx0]
      · have hmem : lower x ∈ s' := hlower_mem x hx
        simp [hx0, hmem, hmono]
    · intro b hbS' hbs
      have htb : t b = 0 := ht.supp b hbs
      by_cases hb0 : (ofLex b).1 = 0
      · simp [hb0]
      · by_cases hmem : lower b ∈ s'
        · simp [hb0, hmem, htb]
        · simp [hb0, hmem]
  rw [hsumR, hInsert, hsumS', hreduce]

/-- Expansion of `wordEval` of a list starting with the unit at power zero, using the string
relation. -/
theorem wordEval_leading_string (u : List (ℕ ×ₗ I)) :
    wordEval deg C s K t (toLex (0, one) :: u)
      = -(∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
                  ((fun l : ↥s => t l.1) ∘ w) *
                ∑ i : Fin m,
                  (if (ofLex ((w i).1)).1 = 0 then 0 else
                    C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u)))
        - (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
                  ((fun l : ↥s => t l.1) ∘ w) *
                ∑ r : Fin u.length,
                  (if (ofLex (u.get r)).1 = 0 then 0 else
                    C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))
        + (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
                  ((fun l : ↥s => t l.1) ∘ w) *
                (match List.ofFn (fun j => (w j).1) ++ u with
                  | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
                  | _ => 0)) := by
  classical
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let tS : ↥s → B := fun l => t l.1
  rw [wordEval_def, wordSeries_def]
  have hterm : ∀ m : ℕ,
      wordSum dg m (fun w => C (List.ofFn (fun i => (w i).1) ++ toLex (0, one) :: u)) tS
      = -(∑ w : Fin m → ↥s,
            wordProd (dg ∘ w) (tS ∘ w) *
              ∑ i : Fin m,
                (if (ofLex ((w i).1)).1 = 0 then 0 else
                  C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u)))
        - (∑ w : Fin m → ↥s,
            wordProd (dg ∘ w) (tS ∘ w) *
              ∑ r : Fin u.length,
                (if (ofLex (u.get r)).1 = 0 then 0 else
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))
        + (∑ w : Fin m → ↥s,
            wordProd (dg ∘ w) (tS ∘ w) *
              (match List.ofFn (fun j => (w j).1) ++ u with
                | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
                | _ => 0)) := by
    intro m
    rw [wordSum_def, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    let zs : List (ℕ ×ₗ I) := List.ofFn (fun i : Fin m => (w i).1)
    have hy : ¬ Odd (letterDeg deg (toLex (0, one))) := by
      rw [letterDeg_toLex]
      simp [hC.deg_one]
    have hmove := C_append_even_cons (d := letterDeg deg) (C := C) hC.symm
      (y := toLex (0, one)) hy zs u
    have hstr := hC.string (zs ++ u)
    have hsum := sum_fin_get_set_append_ofFn (low := lower)
      (p := fun x : ℕ ×ₗ I => (ofLex x).1 = 0) (C := C)
      (f := fun i : Fin m => (w i).1) (u := u)
    have hCval : C (zs ++ toLex (0, one) :: u) =
        -( (∑ i : Fin m,
              (if (ofLex ((w i).1)).1 = 0 then 0 else
                C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u))) +
           (∑ r : Fin u.length,
              (if (ofLex (u.get r)).1 = 0 then 0 else
                C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))) +
        (match zs ++ u with
          | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
          | _ => 0) := by
      have h1 : C (zs ++ toLex (0, one) :: u) = C (toLex (0, one) :: (zs ++ u)) := by
        simpa [List.append_assoc] using hmove
      rw [h1, hstr, hsum]
      -- convert zs to ofFn
      rfl
    have hCval2 : C (List.ofFn (fun i : Fin m => (w i).1) ++ toLex (0, one) :: u) =
        -( (∑ i : Fin m,
              (if (ofLex ((w i).1)).1 = 0 then 0 else
                C ((List.ofFn (fun j => (w j).1)).set i.val (lower ((w i).1)) ++ u))) +
           (∑ r : Fin u.length,
              (if (ofLex (u.get r)).1 = 0 then 0 else
                C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))) +
        (match List.ofFn (fun j => (w j).1) ++ u with
          | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
          | _ => 0) := by
      simpa [zs] using hCval
    rw [hCval2]
    rw [mul_add, mul_neg, mul_add, neg_add]
    abel
  simp only [dg, tS] at hterm ⊢
  simp_rw [hterm]
  simp only [smul_add, smul_neg, smul_sub]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  abel

/-- The lowered terms inside the suffix `u` in the string expansion equal the word evaluations
with one suffix letter lowered. -/
theorem wordEval_leading_lowered_suffix (u : List (ℕ ×ₗ I)) :
    (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
      ∑ w : Fin m → ↥s,
        wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) *
          ∑ r : Fin u.length,
            (if (ofLex (u.get r)).1 = 0 then 0 else
              C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))
    = ∑ r : Fin u.length,
        (if (ofLex (u.get r)).1 = 0 then 0 else
          wordEval deg C s K t (u.set r.val (lower (u.get r)))) := by
  classical
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let tS : ↥s → B := fun l => t l.1
  have hLto :
      (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ w : Fin m → ↥s,
          wordProd (dg ∘ w) (tS ∘ w) *
            ∑ r : Fin u.length,
              (if (ofLex (u.get r)).1 = 0 then 0 else
                C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))
      = ∑ m ∈ Finset.range (K + 1), ∑ r : Fin u.length,
          ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd (dg ∘ w) (tS ∘ w) *
                (if (ofLex (u.get r)).1 = 0 then 0 else
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    simp_rw [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hRto :
      (∑ r : Fin u.length,
        (if (ofLex (u.get r)).1 = 0 then 0 else
          wordEval deg C s K t (u.set r.val (lower (u.get r)))))
      = ∑ r : Fin u.length,
          (if (ofLex (u.get r)).1 = 0 then 0 else
            ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
              ∑ w : Fin m → ↥s,
                wordProd (dg ∘ w) (tS ∘ w) *
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [List.get_eq_getElem]
    by_cases hp : (ofLex (u[r.val])).1 = 0
    · simp [hp]
    · simp only [if_neg hp]
      rw [wordEval_def, wordSeries_def]
      simp only [wordSum_def, dg, tS]
  have hswap :
      (∑ m ∈ Finset.range (K + 1), ∑ r : Fin u.length,
          ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd (dg ∘ w) (tS ∘ w) *
                (if (ofLex (u.get r)).1 = 0 then 0 else
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))
      = ∑ r : Fin u.length, ∑ m ∈ Finset.range (K + 1),
          ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd (dg ∘ w) (tS ∘ w) *
                (if (ofLex (u.get r)).1 = 0 then 0 else
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))) :=
    Finset.sum_comm
  have hcollapse :
      (∑ r : Fin u.length, ∑ m ∈ Finset.range (K + 1),
          ((m.factorial : ℂ)⁻¹) •
            ∑ w : Fin m → ↥s,
              wordProd (dg ∘ w) (tS ∘ w) *
                (if (ofLex (u.get r)).1 = 0 then 0 else
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))))
      = ∑ r : Fin u.length,
          (if (ofLex (u.get r)).1 = 0 then 0 else
            ∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
              ∑ w : Fin m → ↥s,
                wordProd (dg ∘ w) (tS ∘ w) *
                  C (List.ofFn (fun j => (w j).1) ++ u.set r.val (lower (u.get r)))) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [List.get_eq_getElem]
    by_cases hp : (ofLex (u[r.val])).1 = 0
    · simp [hp]
    · simp [hp]
  simp only [dg, tS] at hLto hswap hcollapse hRto ⊢
  rw [hLto, hswap, hcollapse, ← hRto]

/-- The pairing term in the string expansion of `wordEval` vanishes except for a suffix of
length two. -/
theorem wordEval_leading_pairing (u : List (ℕ ×ₗ I)) (hu : 2 ≤ u.length) :
    (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
      ∑ w : Fin m → ↥s,
        wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) *
          (match List.ofFn (fun j => (w j).1) ++ u with
            | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
            | _ => 0))
    = (match u with
        | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
        | _ => 0) := by
  classical
  have hpair_zero : ∀ L : List (ℕ ×ₗ I), L.length ≠ 2 →
      (match L with
        | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
        | _ => 0) = 0 := by
    intro L hL
    cases L with
    | nil => rfl
    | cons a L1 =>
      cases L1 with
      | nil => rfl
      | cons b L2 =>
        cases L2 with
        | nil => exact absurd (by simp) hL
        | cons c L3 => rfl
  cases u with
  | nil => simp at hu
  | cons x u1 =>
    cases u1 with
    | nil => simp at hu
    | cons y u2 =>
      cases u2 with
      | nil =>
        -- u = [x, y]
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
          let w0 : Fin 0 → ↥s := fun i => i.elim0
          rw [Finset.sum_eq_single w0]
          · simp [w0, wordProd_zero]
          · intro w _ hw
            exfalso
            apply hw
            funext i
            exact i.elim0
          · intro h
            exact absurd (Finset.mem_univ w0) h
        · intro m _ hm
          have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          rw [Finset.sum_eq_zero]
          · simp
          · intro w _
            have hlen : (List.ofFn (fun j : Fin m => (w j).1) ++ [x, y]).length ≠ 2 := by
              intro h
              have hlen' : (List.ofFn (fun j : Fin m => (w j).1) ++ [x, y]).length = m + 2 := by
                simp
              omega
            have hmatch := hpair_zero (List.ofFn (fun j : Fin m => (w j).1) ++ [x, y]) hlen
            exact (congrArg (fun z => wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
                ((fun l : ↥s => t l.1) ∘ w) * z) hmatch).trans (mul_zero _)
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h
      | cons z u3 =>
        have hvanish : ∀ m : ℕ,
            (∑ w : Fin m → ↥s,
              wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
                  ((fun l : ↥s => t l.1) ∘ w) *
                (match List.ofFn (fun j : Fin m => (w j).1) ++ (x :: y :: z :: u3) with
                  | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
                  | _ => 0)) = 0 := by
          intro m
          refine Finset.sum_eq_zero fun w _ => ?_
          have hlen : (List.ofFn (fun j : Fin m => (w j).1) ++ (x :: y :: z :: u3)).length ≠ 2 := by
            intro h
            have hlen' : (List.ofFn (fun j : Fin m => (w j).1) ++ (x :: y :: z :: u3)).length =
                m + (x :: y :: z :: u3).length := by simp
            have : 3 ≤ (x :: y :: z :: u3).length := by simp
            omega
          have hmatch := hpair_zero (List.ofFn (fun j : Fin m => (w j).1) ++ (x :: y :: z :: u3)) hlen
          exact (congrArg (fun z => wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) * z) hmatch).trans (mul_zero _)
        change _ = (0 : B)
        refine Finset.sum_eq_zero fun m _ => ?_
        exact (congrArg (fun z => ((m.factorial : ℂ)⁻¹) • z) (hvanish m)).trans (smul_zero _)

theorem wordEval_string (u : List (ℕ ×ₗ I)) (hu : 2 ≤ u.length) :
    wordEval deg C s K t (toLex (0, one) :: u) +
      (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x * wordEval deg C s K t (lower x :: u)) =
    -(∑ r : Fin u.length, if (ofLex (u.get r)).1 = 0 then 0 else
        wordEval deg C s K t (u.set r (lower (u.get r)))) +
    (match u with
      | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
      | _ => 0) := by
  rw [wordEval_leading_string (hP := hP) (hC := hC) (ht := ht) u,
    wordEval_lower_shift (hP := hP) (hC := hC) (ht := ht) u,
    wordEval_leading_lowered_suffix (hP := hP) (hC := hC) (ht := ht) u,
    wordEval_leading_pairing (hP := hP) (hC := hC) (ht := ht) u hu]
  abel

/-- The pairing term for a suffix of length one. -/
theorem wordEval_leading_pairing_one (b : I) :
    (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
      ∑ w : Fin m → ↥s,
        wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) *
          (match List.ofFn (fun j => (w j).1) ++ [toLex (0, b)] with
            | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
            | _ => 0))
    = (∑ x ∈ s, if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0) := by
  classical
  have hpair_zero : ∀ L : List (ℕ ×ₗ I), L.length ≠ 2 →
      (match L with
        | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
        | _ => 0) = 0 := by
    intro L hL
    cases L with
    | nil => rfl
    | cons a L1 =>
      cases L1 with
      | nil => rfl
      | cons b L2 =>
        cases L2 with
        | nil => exact absurd (by simp) hL
        | cons c L3 => rfl
  by_cases hK : K = 0
  · subst hK
    have hL : (∑ m ∈ Finset.range (0 + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ w : Fin m → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            (match List.ofFn (fun j => (w j).1) ++ [toLex (0, b)] with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      have hinner : (∑ w : Fin 0 → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            (match List.ofFn (fun j => (w j).1) ++ [toLex (0, b)] with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0)) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        have hlen : (List.ofFn (fun j : Fin 0 => (w j).1) ++ [toLex (0, b)]).length ≠ 2 := by
          simp
        have hmatch := hpair_zero (List.ofFn (fun j : Fin 0 => (w j).1) ++ [toLex (0, b)]) hlen
        exact (congrArg (fun z => wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) * z) hmatch).trans (mul_zero _)
      rw [hinner, smul_zero]
    have hR : (∑ x ∈ s, if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have htx : t x = 0 := by
        have h := ht.nil [x] (by simp)
        simpa using h
      simp [htx]
    exact hL.trans hR.symm
  · have hKpos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    rw [Finset.sum_eq_single 1]
    · have hfac1 : (((1 : ℕ).factorial : ℂ)⁻¹) = 1 := by simp
      rw [hfac1, one_smul]
      let e : (Fin 1 → ↥s) ≃ ↥s :=
        { toFun := fun w => w 0
          invFun := fun x => fun _ => x
          left_inv := fun w => by
            funext i
            fin_cases i
            rfl
          right_inv := fun x => rfl }
      have hsum : (∑ w : Fin 1 → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            (match List.ofFn (fun j => (w j).1) ++ [toLex (0, b)] with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0))
          = ∑ x : ↥s, t x.1 * (if (ofLex x.1).1 = 0 then g (ofLex x.1).2 b else 0) := by
        refine Fintype.sum_equiv e _ _ fun w => ?_
        have hlist : List.ofFn (fun j : Fin 1 => (w j).1) ++ [toLex (0, b)] =
            [(w 0).1, toLex (0, b)] := by
          rw [List.ofFn_succ]
          simp
        have hwp : wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) = t (w 0).1 := by
          rw [wordProd_def]
          have hlist1 : List.ofFn (fun i : Fin 1 => ((fun l : ↥s => t l.1) ∘ w) i) =
              [t (w 0).1] := by
            rw [List.ofFn_succ]
            simp
          rw [hlist1, List.prod_singleton]
          have hle : oddCount ((fun l : ↥s => letterDeg deg l.1) ∘ w) ≤ 1 := by
            rw [oddCount_def, Fin.sum_univ_one]
            split_ifs <;> simp
          rw [Nat.choose_eq_zero_of_lt (by omega : oddCount ((fun l : ↥s => letterDeg deg l.1) ∘ w) < 2)]
          simp
        rw [hlist, hwp]
        simp [e, ofLex_toLex]
      have hR1 : (∑ x : ↥s, t x.1 * (if (ofLex x.1).1 = 0 then g (ofLex x.1).2 b else 0))
          = ∑ x ∈ s, if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0 := by
        calc (∑ x : ↥s, t x.1 * (if (ofLex x.1).1 = 0 then g (ofLex x.1).2 b else 0))
            = ∑ x : ↥s, (if (ofLex x.1).1 = 0 then t x.1 * g (ofLex x.1).2 b else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hp : (ofLex x.1).1 = 0
                · simp [hp]
                · simp [hp]
          _ = ∑ x ∈ s, if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0 :=
                sum_subtype_finset s (fun x => if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0)
      exact hsum.trans hR1
    · intro m hmne _
      have hinner : (∑ w : Fin m → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            (match List.ofFn (fun j => (w j).1) ++ [toLex (0, b)] with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0 then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0)) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        have hlen : (List.ofFn (fun j : Fin m => (w j).1) ++ [toLex (0, b)]).length ≠ 2 := by
          intro h
          have hlen' : (List.ofFn (fun j : Fin m => (w j).1) ++ [toLex (0, b)]).length = m + 1 := by
            simp
          omega
        have hmatch := hpair_zero (List.ofFn (fun j : Fin m => (w j).1) ++ [toLex (0, b)]) hlen
        exact (congrArg (fun z => wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
            ((fun l : ↥s => t l.1) ∘ w) * z) hmatch).trans (mul_zero _)
      exact (congrArg (fun z => ((m.factorial : ℂ)⁻¹) • z) hinner).trans (smul_zero _)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega : 1 < K + 1)) h

theorem wordEval_string_one (b : I) :
    wordEval deg C s K t [toLex (0, one), toLex (0, b)] +
      (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
        t x * wordEval deg C s K t [lower x, toLex (0, b)]) =
    ∑ x ∈ s, if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0 := by
  classical
  have hLead := wordEval_leading_string (hP := hP) (hC := hC) (ht := ht) [toLex (0, b)]
  have hLow := wordEval_lower_shift (hP := hP) (hC := hC) (ht := ht) [toLex (0, b)]
  have hSuf := wordEval_leading_lowered_suffix (hP := hP) (hC := hC) (ht := ht) [toLex (0, b)]
  have hPair := wordEval_leading_pairing_one (hP := hP) (hC := hC) (ht := ht) b
  have hBzero :
      (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ w : Fin m → ↥s,
          wordProd ((fun l : ↥s => letterDeg deg l.1) ∘ w)
              ((fun l : ↥s => t l.1) ∘ w) *
            ∑ r : Fin ([toLex (0, b)] : List (ℕ ×ₗ I)).length,
              (if (ofLex (([toLex (0, b)] : List (ℕ ×ₗ I)).get r)).1 = 0 then 0 else
                C (List.ofFn (fun j => (w j).1) ++
                  ([toLex (0, b)] : List (ℕ ×ₗ I)).set r.val
                    (lower (([toLex (0, b)] : List (ℕ ×ₗ I)).get r))))) = 0 := by
    rw [hSuf]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hrval : r.val = 0 := by
      have hlt' : r.val < 1 := by simpa using r.isLt
      omega
    have hr : r = 0 := Fin.ext hrval
    subst hr
    simp
  rw [hLead, hLow, hBzero, hPair]
  abel

/-- The `trr` relation expanded at the level of a single word sum. -/
theorem wordSum_trr_expand (k : ℕ) (a : I) (x y : ℕ ×ₗ I) (m : ℕ) :
    wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) m
      (fun w : Fin m → ↥s =>
        C (List.ofFn (fun i => (w i).1) ++ [toLex (k + 1, a), x, y]))
      (fun l => t l.1)
    = -∑ i ∈ Finset.range (m + 1), m.choose i •
        ∑ e : I, ∑ f : I,
          wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) i
            (fun w : Fin i → ↥s =>
              C (List.ofFn (fun j => (w j).1) ++ [toLex (k, a), toLex (0, e)]))
            (fun l => t l.1) * D f e *
          wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) (m - i)
            (fun w : Fin (m - i) → ↥s =>
              C (List.ofFn (fun j => (w j).1) ++ [toLex (0, f), x, y]))
            (fun l => t l.1) := by
  classical
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let tS : ↥s → B := fun l => t l.1
  rw [wordSum_def]
  have hterm_w : ∀ w : Fin m → ↥s,
      wordProd (dg ∘ w) (tS ∘ w) *
        C (List.ofFn (fun i => (w i).1) ++ [toLex (k + 1, a), x, y])
      = -∑ S : Finset (Fin m), ∑ e : I, ∑ f : I,
          (wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
              (tS ∘ fun i => w (S.orderEmbOfFin rfl i)) *
            C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
              [toLex (k, a), toLex (0, e)])) *
            D f e *
          (wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
              (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i)) *
            C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
              [toLex (0, f), x, y])) := by
    intro w
    have hcomm : ∀ u v,
        SuperCommute ((dg ∘ w) u) ((dg ∘ w) v) ((tS ∘ w) u) ((tS ∘ w) v) :=
      fun u v => hP.comm _ _ _ _ (ht.mem (w u)) (ht.mem (w v))
    rw [hC.trr (fun i : Fin m => (w i).1) k a x y]
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    have hwpI_word :
        wordProd (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i))
            (fun i => (tS ∘ w) (S.orderEmbOfFin rfl i)) =
          wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
            (tS ∘ fun i => w (S.orderEmbOfFin rfl i)) := by
      congr 1 <;> rfl
    have hwpJ_word :
        wordProd (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))
            (fun i => (tS ∘ w) (Sᶜ.orderEmbOfFin rfl i)) =
          wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
            (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i)) := by
      congr 1 <;> rfl
    have hsplit := wordProd_split (dg ∘ w) (tS ∘ w) hcomm S
    have hsplit' : wordProd (dg ∘ w) (tS ∘ w) =
        (((-1 : ℤ) ^ inversionCount (dg ∘ w) S Sᶜ) *
          ((-1 : ℤ) ^ (oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
            oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))))) •
          (wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
              (tS ∘ fun i => w (S.orderEmbOfFin rfl i)) *
            wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
              (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))) := by
      rw [hsplit]
      congr 1
    rw [mul_smul_comm]
    have hpull : wordProd (dg ∘ w) (tS ∘ w) *
          (∑ e : I, ∑ f : I,
            C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
                [toLex (k, a), toLex (0, e)]) *
              D f e *
            C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
                [toLex (0, f), x, y])) =
        ∑ e : I, ∑ f : I,
          wordProd (dg ∘ w) (tS ∘ w) *
            (C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
                [toLex (k, a), toLex (0, e)]) *
              D f e *
            C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
                [toLex (0, f), x, y])) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
    rw [hpull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hA : ((-1 : ℤ) ^ (inversionCount (dg ∘ w) S Sᶜ)) *
        ((-1 : ℤ) ^ (inversionCount (dg ∘ w) S Sᶜ)) = 1 := by
      rw [← mul_pow]; simp
    have hB : ((-1 : ℤ) ^ ((oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
          oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))))) *
        ((-1 : ℤ) ^ ((oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
          oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))))) = 1 := by
      rw [← mul_pow]; simp
    have hsign_total :
        ((-1 : ℤ) ^ (inversionCount (dg ∘ w) S Sᶜ +
            oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i)).1) *
            oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i)).1))) *
        (((-1 : ℤ) ^ inversionCount (dg ∘ w) S Sᶜ) *
          ((-1 : ℤ) ^ (oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
            oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))))) = 1 := by
      rw [pow_add]
      have hI : oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i)).1) =
          oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) := rfl
      have hJ : oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i)).1) =
          oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i)) := rfl
      rw [hI, hJ]
      calc ((-1 : ℤ) ^ inversionCount (dg ∘ w) S Sᶜ *
              (-1 : ℤ) ^ (oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
                oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i)))) *
            ((-1 : ℤ) ^ inversionCount (dg ∘ w) S Sᶜ *
              (-1 : ℤ) ^ (oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
                oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))))
          = (((-1 : ℤ) ^ inversionCount (dg ∘ w) S Sᶜ) *
              ((-1 : ℤ) ^ inversionCount (dg ∘ w) S Sᶜ)) *
            (((-1 : ℤ) ^ (oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
                oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i)))) *
              ((-1 : ℤ) ^ (oddCount (fun i => (dg ∘ w) (S.orderEmbOfFin rfl i)) *
                oddCount (fun i => (dg ∘ w) (Sᶜ.orderEmbOfFin rfl i))))) := by ring
        _ = 1 := by rw [hA, hB, mul_one]
    rw [hsplit']
    simp only [dg, Function.comp_def] at hsign_total ⊢
    rw [smul_mul_assoc, smul_smul, hsign_total, one_smul]
    exact rearrange_central
      (wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
        (tS ∘ fun i => w (S.orderEmbOfFin rfl i)))
      (wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
        (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i)))
      (C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
        [toLex (k, a), toLex (0, e)]))
      (D f e)
      (C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
        [toLex (0, f), x, y]))
      (fun z => hC.central _ z) (fun z => hC.central_D f e z)
  rw [Finset.sum_congr rfl fun w _ => hterm_w w]
  rw [Finset.sum_neg_distrib]
  apply neg_injective
  rw [Finset.sum_comm]
  have hfactor : ∀ (S : Finset (Fin m)) (e f : I),
      (∑ w : Fin m → ↥s,
        (wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
            (tS ∘ fun i => w (S.orderEmbOfFin rfl i)) *
          C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
            [toLex (k, a), toLex (0, e)])) *
          D f e *
        (wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
            (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i)) *
          C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
            [toLex (0, f), x, y])))
      = wordSum dg S.card
          (fun wI : Fin S.card → ↥s =>
            C (List.ofFn (fun i => (wI i).1) ++ [toLex (k, a), toLex (0, e)])) tS *
        D f e *
        wordSum dg Sᶜ.card
          (fun wJ : Fin Sᶜ.card → ↥s =>
            C (List.ofFn (fun i => (wJ i).1) ++ [toLex (0, f), x, y])) tS := by
    intro S e f
    let F : (Fin m → ↥s) → B := fun w =>
      (wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
          (tS ∘ fun i => w (S.orderEmbOfFin rfl i)) *
        C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
          [toLex (k, a), toLex (0, e)])) *
        D f e *
      (wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
          (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i)) *
        C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
          [toLex (0, f), x, y]))
    let ρ : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin m := finSumEquivOfFinset rfl rfl
    let eqv : (Fin m → ↥s) ≃ (Fin S.card → ↥s) × (Fin Sᶜ.card → ↥s) :=
      (Equiv.arrowCongr ρ.symm (Equiv.refl ↥s)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
    let A : (Fin S.card → ↥s) → B := fun wI =>
      wordProd (dg ∘ wI) (tS ∘ wI) *
        C (List.ofFn (fun i => (wI i).1) ++ [toLex (k, a), toLex (0, e)])
    let Bf : (Fin Sᶜ.card → ↥s) → B := fun wJ =>
      wordProd (dg ∘ wJ) (tS ∘ wJ) *
        C (List.ofFn (fun i => (wJ i).1) ++ [toLex (0, f), x, y])
    let G : (Fin S.card → ↥s) × (Fin Sᶜ.card → ↥s) → B :=
      fun p => A p.1 * D f e * Bf p.2
    have hGF : ∀ w, F w = G (eqv w) := by
      intro w
      simp only [F, G, A, Bf, eqv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow,
        Equiv.refl_apply, Function.comp_apply]
      rfl
    rw [show (∑ w, F w) = ∑ p, G p from Fintype.sum_equiv eqv F G hGF]
    rw [Fintype.sum_prod_type]
    have hsum1 : (∑ a : Fin S.card → ↥s, ∑ b : Fin Sᶜ.card → ↥s, G (a, b))
        = (∑ a, A a) * D f e * (∑ b, Bf b) := by
      calc (∑ a : Fin S.card → ↥s, ∑ b : Fin Sᶜ.card → ↥s, G (a, b))
          = ∑ a : Fin S.card → ↥s, (A a * D f e) * (∑ b, Bf b) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [G]
              rw [Finset.mul_sum]
          _ = (∑ a : Fin S.card → ↥s, A a * D f e) * (∑ b, Bf b) := by
              exact (Finset.sum_mul (s := Finset.univ) (f := fun a : Fin S.card → ↥s => A a * D f e)
                (a := ∑ b, Bf b)).symm
          _ = ((∑ a : Fin S.card → ↥s, A a) * D f e) * (∑ b, Bf b) := by
              congr 1
              exact (Finset.sum_mul (s := Finset.univ) (f := A) (a := D f e)).symm
    have hAeq : (∑ a : Fin S.card → ↥s, A a) =
        wordSum dg S.card (fun wI : Fin S.card → ↥s =>
          C (List.ofFn (fun i => (wI i).1) ++ [toLex (k, a), toLex (0, e)])) tS := by
      rw [wordSum_def]
    have hBeq : (∑ b : Fin Sᶜ.card → ↥s, Bf b) =
        wordSum dg Sᶜ.card (fun wJ : Fin Sᶜ.card → ↥s =>
          C (List.ofFn (fun i => (wJ i).1) ++ [toLex (0, f), x, y])) tS := by
      rw [wordSum_def]
    rw [hsum1, hAeq, hBeq]
  have hScollapse : ∀ S : Finset (Fin m),
      (∑ w : Fin m → ↥s, ∑ e : I, ∑ f : I,
        (wordProd (dg ∘ fun i => w (S.orderEmbOfFin rfl i))
            (tS ∘ fun i => w (S.orderEmbOfFin rfl i)) *
          C (List.ofFn (fun i => (w (S.orderEmbOfFin rfl i)).1) ++
            [toLex (k, a), toLex (0, e)])) *
          D f e *
        (wordProd (dg ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i))
            (tS ∘ fun i => w (Sᶜ.orderEmbOfFin rfl i)) *
          C (List.ofFn (fun i => (w (Sᶜ.orderEmbOfFin rfl i)).1) ++
            [toLex (0, f), x, y])))
      = ∑ e : I, ∑ f : I,
          wordSum dg S.card
            (fun wI : Fin S.card → ↥s =>
              C (List.ofFn (fun i => (wI i).1) ++ [toLex (k, a), toLex (0, e)])) tS *
            D f e *
          wordSum dg Sᶜ.card
            (fun wJ : Fin Sᶜ.card → ↥s =>
              C (List.ofFn (fun i => (wJ i).1) ++ [toLex (0, f), x, y])) tS := by
    intro S
    calc (∑ w : Fin m → ↥s, ∑ e : I, ∑ f : I, _)
        = ∑ e : I, ∑ w : Fin m → ↥s, ∑ f : I, _ := Finset.sum_comm
      _ = ∑ e : I, ∑ f : I, ∑ w : Fin m → ↥s, _ := by
            refine Finset.sum_congr rfl fun e _ => ?_
            exact Finset.sum_comm
      _ = ∑ e : I, ∑ f : I,
          wordSum dg S.card
            (fun wI : Fin S.card → ↥s =>
              C (List.ofFn (fun i => (wI i).1) ++ [toLex (k, a), toLex (0, e)])) tS *
            D f e *
          wordSum dg Sᶜ.card
            (fun wJ : Fin Sᶜ.card → ↥s =>
              C (List.ofFn (fun i => (wJ i).1) ++ [toLex (0, f), x, y])) tS := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
            exact hfactor S e f
  rw [Finset.sum_congr rfl fun S _ => hScollapse S]
  let W : ℕ → B := fun i =>
    ∑ e : I, ∑ f : I,
      wordSum dg i
        (fun wI : Fin i → ↥s =>
          C (List.ofFn (fun j => (wI j).1) ++ [toLex (k, a), toLex (0, e)])) tS *
        D f e *
      wordSum dg (m - i)
        (fun wJ : Fin (m - i) → ↥s =>
          C (List.ofFn (fun j => (wJ j).1) ++ [toLex (0, f), x, y])) tS
  have hW : ∀ S : Finset (Fin m),
      (∑ e : I, ∑ f : I,
        wordSum dg S.card
          (fun wI : Fin S.card → ↥s =>
            C (List.ofFn (fun i => (wI i).1) ++ [toLex (k, a), toLex (0, e)])) tS *
          D f e *
        wordSum dg Sᶜ.card
          (fun wJ : Fin Sᶜ.card → ↥s =>
            C (List.ofFn (fun i => (wJ i).1) ++ [toLex (0, f), x, y])) tS)
      = W S.card := by
    intro S
    dsimp only [W]
    have hc : Sᶜ.card = m - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [hc]
  simp_rw [hW]
  have hcard := Finset.sum_powerset_apply_card (fun i => W i) (x := (Finset.univ : Finset (Fin m)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard]

theorem wordEval_trr (k : ℕ) (a : I) (x y : ℕ ×ₗ I) :
    wordEval deg C s K t [toLex (k + 1, a), x, y] =
      -∑ f, lead deg D C s K t (toLex (k, a)) f * wordEval deg C s K t [toLex (0, f), x, y]
:= by
  classical
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let tS : ↥s → B := fun l => t l.1
  let W : ℕ → I → B := fun i e =>
    wordSum dg i (fun w : Fin i → ↥s =>
      C (List.ofFn (fun j => (w j).1) ++ [toLex (k, a), toLex (0, e)])) tS
  let V : ℕ → I → B := fun j f =>
    wordSum dg j (fun w : Fin j → ↥s =>
      C (List.ofFn (fun j => (w j).1) ++ [toLex (0, f), x, y])) tS
  have hWVprod : ∀ (i j : ℕ) (wI : Fin i → ↥s) (wJ : Fin j → ↥s),
      K ≤ i + j →
      wordProd (dg ∘ wI) (tS ∘ wI) * wordProd (dg ∘ wJ) (tS ∘ wJ) = 0 := by
    intro i j wI wJ hij
    rw [wordProd_def, wordProd_def, smul_mul_smul_comm]
    have hprod : (List.ofFn (tS ∘ wI)).prod *
        (List.ofFn (tS ∘ wJ)).prod = 0 := by
      rw [← List.prod_append]
      have h := ht.nil (List.ofFn (fun r : Fin i => (wI r).1) ++
        List.ofFn (fun r : Fin j => (wJ r).1)) (by simp; omega)
      simpa [List.map_append, List.map_ofFn, tS, Function.comp_def] using h
    rw [hprod, smul_zero]
  have hWVzero : ∀ i j, K ≤ i + j → ∀ e f, W i e * V j f = 0 := by
    intro i j hij e f
    simp only [W, V]
    rw [wordSum_def, wordSum_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun wI _ => Finset.sum_eq_zero fun wJ _ => ?_
    have hC1cent : ∀ z : B,
        C (List.ofFn (fun r : Fin i => (wI r).1) ++ [toLex (k, a), toLex (0, e)]) * z =
          z * C (List.ofFn (fun r : Fin i => (wI r).1) ++ [toLex (k, a), toLex (0, e)]) :=
      fun z => hC.central _ z
    have hC2cent : ∀ z : B,
        C (List.ofFn (fun r : Fin j => (wJ r).1) ++ [toLex (0, f), x, y]) * z =
          z * C (List.ofFn (fun r : Fin j => (wJ r).1) ++ [toLex (0, f), x, y]) :=
      fun z => hC.central _ z
    have hrearr :
        (wordProd (dg ∘ wI) (tS ∘ wI) *
            C (List.ofFn (fun r : Fin i => (wI r).1) ++ [toLex (k, a), toLex (0, e)])) *
          (wordProd (dg ∘ wJ) (tS ∘ wJ) *
            C (List.ofFn (fun r : Fin j => (wJ r).1) ++ [toLex (0, f), x, y]))
        = (wordProd (dg ∘ wI) (tS ∘ wI) * wordProd (dg ∘ wJ) (tS ∘ wJ)) *
          (C (List.ofFn (fun r : Fin i => (wI r).1) ++ [toLex (k, a), toLex (0, e)]) *
            C (List.ofFn (fun r : Fin j => (wJ r).1) ++ [toLex (0, f), x, y])) := by
      set wpI := wordProd (dg ∘ wI) (tS ∘ wI)
      set wpJ := wordProd (dg ∘ wJ) (tS ∘ wJ)
      set C1 := C (List.ofFn (fun r : Fin i => (wI r).1) ++ [toLex (k, a), toLex (0, e)])
      set C2 := C (List.ofFn (fun r : Fin j => (wJ r).1) ++ [toLex (0, f), x, y])
      calc (wpI * C1) * (wpJ * C2)
          = wpI * (C1 * (wpJ * C2)) := by rw [mul_assoc]
        _ = wpI * ((C1 * wpJ) * C2) := by rw [← mul_assoc C1 wpJ C2]
        _ = wpI * ((wpJ * C1) * C2) := by rw [hC1cent wpJ]
        _ = wpI * (wpJ * (C1 * C2)) := by rw [mul_assoc wpJ C1 C2]
        _ = (wpI * wpJ) * (C1 * C2) := by rw [← mul_assoc]
    rw [hrearr, hWVprod i j wI wJ hij, zero_mul]
  have hWzero : ∀ i j, K ≤ i + j → ∀ e f, W i e * D f e * V j f = 0 := by
    intro i j hij e f
    have hWV := hWVzero i j hij e f
    rw [← hC.central_D f e (W i e), mul_assoc, hWV, mul_zero]
  have hWzero' : ∀ i j, K ≤ i + j → ∀ e f, W i e * D f e * V j f = 0 := hWzero
  have hE1 : ∀ e : I, wordEval deg C s K t [toLex (k, a), toLex (0, e)] =
      ∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹) • W i e := by
    intro e
    rw [wordEval_def, wordSeries_def]
  have hE2 : ∀ f : I, wordEval deg C s K t [toLex (0, f), x, y] =
      ∑ j ∈ Finset.range (K + 1), ((j.factorial : ℂ)⁻¹) • V j f := by
    intro f
    rw [wordEval_def, wordSeries_def]
  have hLHS : wordEval deg C s K t [toLex (k + 1, a), x, y] =
      -∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ i ∈ Finset.range (m + 1), m.choose i •
          ∑ e : I, ∑ f : I, W i e * D f e * V (m - i) f := by
    rw [wordEval_def, wordSeries_def]
    have hterm : ∀ m : ℕ,
        wordSum (Λ := ↥s) (fun l => letterDeg deg l.1) m
          (fun w : Fin m → ↥s =>
            C (List.ofFn (fun i => (w i).1) ++ [toLex (k + 1, a), x, y]))
          (fun l => t l.1)
        = -∑ i ∈ Finset.range (m + 1), m.choose i •
            ∑ e : I, ∑ f : I, W i e * D f e * V (m - i) f := by
      intro m
      rw [wordSum_trr_expand (hP := hP) (hC := hC) (ht := ht) k a x y m]
    simp_rw [hterm]
    simp_rw [smul_neg]
    rw [Finset.sum_neg_distrib]
  have hRHS : (∑ f, lead deg D C s K t (toLex (k, a)) f *
        wordEval deg C s K t [toLex (0, f), x, y])
      = ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), ∑ e : I, ∑ f : I,
          (((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹)) •
            (W i e * D f e * V j f) := by
    simp_rw [lead_def, hE1, hE2]
    -- expand lead and product; reorganize
    have hleadrow : ∀ f : I,
        (∑ e : I, D f e * ∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹) • W i e) =
          ∑ e : I, ∑ i ∈ Finset.range (K + 1),
            ((i.factorial : ℂ)⁻¹) • (W i e * D f e) := by
      intro f
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, hC.central_D f e (W i e)]
    have hrow : ∀ f : I,
        (∑ e : I, D f e *
            ∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹) • W i e) *
          (∑ j ∈ Finset.range (K + 1), ((j.factorial : ℂ)⁻¹) • V j f)
        = ∑ e : I, ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹)) •
              (W i e * D f e * V j f) := by
      intro f
      rw [hleadrow f]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_smul_comm]
    simp_rw [hrow]
    exact sum_four_comm_finset (sa := Finset.univ) (sb := Finset.univ)
      (sc := Finset.range (K + 1)) (sd := Finset.range (K + 1))
      (fun f e i j =>
        (((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹)) • (W i e * D f e * V j f))
  -- binomial rearrangement
  let G : ℕ → ℕ → B := fun i j =>
    ∑ e : I, ∑ f : I, (((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹)) •
      (W i e * D f e * V j f)
  have hG : ∀ i j, K ≤ i + j → G i j = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ => ?_
    rw [hWzero' i j hij e f, smul_zero]
  have hA : (∑ m ∈ Finset.range (K + 1), ((m.factorial : ℂ)⁻¹) •
        ∑ i ∈ Finset.range (m + 1), m.choose i •
          ∑ e : I, ∑ f : I, W i e * D f e * V (m - i) f)
      = ∑ m ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (m + 1), G i (m - i) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hscalar : ((m.factorial : ℂ)⁻¹) * (m.choose i : ℂ) =
        ((i.factorial : ℂ)⁻¹) * (((m - i).factorial : ℂ)⁻¹) := by
      rw [Nat.cast_choose ℂ him]
      push_cast
      have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hi' : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hj : ((m - i).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      field_simp
    rw [← Nat.cast_smul_eq_nsmul ℂ (m.choose i)
      (∑ e : I, ∑ f : I, W i e * D f e * V (m - i) f)]
    rw [smul_smul, hscalar]
    simp only [G, Finset.smul_sum]
  have hG : ∀ i j, K ≤ i + j → G i j = 0 := by
    intro i j hij
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ => ?_
    rw [hWzero' i j hij e f, smul_zero]
  have hdiag : (∑ m ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (m + 1), G i (m - i)) =
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1 - i), G i j :=
    Finset.sum_range_diag_flip (K + 1) G
  have hr : ∀ i ∈ Finset.range (K + 1),
      (∑ j ∈ Finset.range (K + 1 - i), G i j) =
        ∑ j ∈ Finset.range (K + 1), G i j := by
    intro i hi
    refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.sub_le _ _)) fun j _ hj => ?_
    have hij : K ≤ i + j := by
      rw [Finset.mem_range] at hj
      omega
    exact hG i j hij
  rw [hLHS, hRHS]
  congr 1
  rw [hA, hdiag, Finset.sum_congr rfl hr]

/-- Commuting `t x` past a leading coefficient incurs the sign of the total parity of its
arguments. -/
theorem lead_commute (k : ℕ) (a f : I) (x : ℕ ×ₗ I) :
    t x * lead deg D C s K t (toLex (k, a)) f =
      (if Odd (letterDeg deg x) ∧
          Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, f)))
        then (-1 : ℤ) else 1) •
        (lead deg D C s K t (toLex (k, a)) f * t x) := by
  classical
  rw [lead_def, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hD : D f b = 0
  · simp [hD]
  · have hE := wordEval_mul_eq (P := P) hP (deg := deg) (C := C)
      hC.central hC.even s K (ht := ht.mem)
      [toLex (k, a), toLex (0, b)] (t x) (letterDeg deg x) (ht.mem x)
    have hsum : (([toLex (k, a), toLex (0, b)] : List (ℕ ×ₗ I)).map (letterDeg deg)).sum =
        letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, b)) := by simp
    rw [hsum] at hE
    have hpar : Odd (letterDeg deg (toLex (0, b))) ↔
        Odd (letterDeg deg (toLex (0, f))) := by
      have h := (hC.parity_D f b hD).symm
      simpa using h
    have hadd := odd_add_iff_of_odd_iff (a := letterDeg deg (toLex (k, a))) hpar
    have hadd' : Odd ((deg a : ℤ) + (deg b : ℤ)) ↔ Odd ((deg a : ℤ) + (deg f : ℤ)) := by
      simpa [letterDeg_toLex] using hadd
    have hsign :
        (if Odd (letterDeg deg x) ∧
            Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, b)))
          then (-1 : ℤ) else 1) =
        (if Odd (letterDeg deg x) ∧
            Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, f)))
          then (-1 : ℤ) else 1) := by
      simp [hadd']
    calc t x * (D f b * wordEval deg C s K t [toLex (k, a), toLex (0, b)])
        = D f b * (t x * wordEval deg C s K t [toLex (k, a), toLex (0, b)]) := by
            calc t x * (D f b * wordEval deg C s K t [toLex (k, a), toLex (0, b)])
                = (t x * D f b) * wordEval deg C s K t [toLex (k, a), toLex (0, b)] := by
                    rw [mul_assoc]
              _ = (D f b * t x) * wordEval deg C s K t [toLex (k, a), toLex (0, b)] := by
                    rw [← hC.central_D f b (t x)]
              _ = D f b * (t x * wordEval deg C s K t [toLex (k, a), toLex (0, b)]) := by
                    rw [mul_assoc]
      _ = D f b *
            ((if Odd (letterDeg deg x) ∧
                Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, b)))
              then (-1 : ℤ) else 1) •
              (wordEval deg C s K t [toLex (k, a), toLex (0, b)] * t x)) := by
            rw [hE]
      _ = (if Odd (letterDeg deg x) ∧
              Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, b)))
            then (-1 : ℤ) else 1) •
            (D f b * (wordEval deg C s K t [toLex (k, a), toLex (0, b)] * t x)) := by
            rw [mul_smul_comm]
      _ = (if Odd (letterDeg deg x) ∧
              Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, b)))
            then (-1 : ℤ) else 1) •
            ((D f b * wordEval deg C s K t [toLex (k, a), toLex (0, b)]) * t x) := by
            rw [mul_assoc]
      _ = (if Odd (letterDeg deg x) ∧
              Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, f)))
            then (-1 : ℤ) else 1) •
            ((D f b * wordEval deg C s K t [toLex (k, a), toLex (0, b)]) * t x) := by
            rw [hsign]

theorem wordEval_star (k l : ℕ) (a b : I) :
    wordEval deg C s K t [toLex (k, a), toLex (l + 1, b)] +
      wordEval deg C s K t [toLex (k + 1, a), toLex (l, b)] =
    -∑ f, lead deg D C s K t (toLex (k, a)) f *
      wordEval deg C s K t [toLex (0, f), toLex (l, b)] := by
  classical
  have hX : wordEval deg C s K t (toLex (0, one) :: [toLex (k + 1, a), toLex (l + 1, b)]) +
      (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
        wordEval deg C s K t (lower x :: [toLex (k + 1, a), toLex (l + 1, b)])) =
      -(wordEval deg C s K t [toLex (k, a), toLex (l + 1, b)] +
        wordEval deg C s K t [toLex (k + 1, a), toLex (l, b)]) := by
    have h := wordEval_string (hP := hP) (hC := hC) (ht := ht)
      [toLex (k + 1, a), toLex (l + 1, b)] (by simp)
    simp only [List.length_cons, List.length_nil] at h
    rw [Fin.sum_univ_two] at h
    simpa [lower_toLex] using h
  have hTo : wordEval deg C s K t [toLex (0, one), toLex (k + 1, a), toLex (l + 1, b)] =
      -∑ f, lead deg D C s K t (toLex (k, a)) f *
        wordEval deg C s K t [toLex (0, one), toLex (0, f), toLex (l + 1, b)] := by
    have hso : ¬ Odd (letterDeg deg (toLex (0, one))) := by
      rw [letterDeg_toLex, hC.deg_one]
      decide
    have hsw := wordEval_cons_swap (deg := deg) (C := C) hC.symm s K t
      (toLex (0, one)) (toLex (k + 1, a)) [toLex (l + 1, b)]
    have hsw' : wordEval deg C s K t
        [toLex (0, one), toLex (k + 1, a), toLex (l + 1, b)] =
        wordEval deg C s K t
        [toLex (k + 1, a), toLex (0, one), toLex (l + 1, b)] := by
      simpa [letterDeg_toLex, hC.deg_one] using hsw
    rw [hsw', wordEval_trr (hP := hP) (hC := hC) (ht := ht) k a
      (toLex (0, one)) (toLex (l + 1, b))]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    have hsw2 := wordEval_cons_swap (deg := deg) (C := C) hC.symm s K t
      (toLex (0, f)) (toLex (0, one)) [toLex (l + 1, b)]
    simpa [letterDeg_toLex, hC.deg_one] using hsw2
  have hTx : ∀ x : ℕ ×ₗ I,
      (if (ofLex x).1 = 0 then 0 else t x *
        wordEval deg C s K t [lower x, toLex (k + 1, a), toLex (l + 1, b)])
      = -∑ f, lead deg D C s K t (toLex (k, a)) f *
          (if (ofLex x).1 = 0 then 0 else t x *
            wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]) := by
    intro x
    by_cases hx0 : (ofLex x).1 = 0
    · simp [hx0]
    · simp only [if_neg hx0]
      let lx : ℤ := letterDeg deg x
      let sx : ℤ := if Odd lx ∧ Odd ((deg a : ℤ)) then (-1 : ℤ) else 1
      let sL : I → ℤ := fun f => if Odd lx ∧
        Odd ((deg a : ℤ) + (deg f : ℤ)) then (-1 : ℤ) else 1
      let sfx : I → ℤ := fun f => if Odd ((deg f : ℤ)) ∧ Odd lx then (-1 : ℤ) else 1
      have hlx : letterDeg deg (lower x) = lx := by
        simp only [lx, letterDeg_lower]
      have hsx_eq : (if Odd (letterDeg deg (lower x)) ∧
          Odd (letterDeg deg (toLex (k + 1, a))) then (-1 : ℤ) else 1) = sx := by
        simp only [sx, hlx, letterDeg_toLex]
      have hsL_eq : ∀ f : I,
          (if Odd (letterDeg deg x) ∧
              Odd (letterDeg deg (toLex (k, a)) + letterDeg deg (toLex (0, f)))
            then (-1 : ℤ) else 1) = sL f := by
        intro f
        simp only [sL, lx, letterDeg_toLex]
      have hsfx_eq : ∀ f : I,
          (if Odd (letterDeg deg (toLex (0, f))) ∧
              Odd (letterDeg deg (lower x)) then (-1 : ℤ) else 1) = sfx f := by
        intro f
        simp only [sfx, hlx, letterDeg_toLex]
      have hsign_prod : ∀ f : I, sx * (sL f * sfx f) = 1 := by
        intro f
        dsimp only [sx, sL, sfx]
        by_cases hx : Odd lx
        · by_cases ha : Odd ((deg a : ℤ))
          · by_cases hf : Odd ((deg f : ℤ))
            · have hs : Even ((deg a : ℤ) + (deg f : ℤ)) := Odd.add_odd ha hf
              have hns := Int.not_odd_iff_even.mpr hs
              simp [hx, ha, hf, hns]
            · have hbe := Int.not_odd_iff_even.mp hf
              have hs := Odd.add_even ha hbe
              simp [hx, ha, hf, hs]
          · by_cases hf : Odd ((deg f : ℤ))
            · have hae := Int.not_odd_iff_even.mp ha
              have hs := Even.add_odd hae hf
              simp [hx, ha, hf, hs]
            · have hae := Int.not_odd_iff_even.mp ha
              have hbe := Int.not_odd_iff_even.mp hf
              have hs := Even.add hae hbe
              have hns := Int.not_odd_iff_even.mpr hs
              simp [hx, ha, hf, hns]
        · simp [hx]
      rw [wordEval_cons_swap (deg := deg) (C := C) hC.symm s K t
        (lower x) (toLex (k + 1, a)) [toLex (l + 1, b)]]
      rw [hsx_eq, wordEval_trr (hP := hP) (hC := hC) (ht := ht) k a (lower x)
        (toLex (l + 1, b))]
      rw [mul_smul_comm, mul_neg, Finset.mul_sum, smul_neg]
      have hpos : sx • (∑ f : I, t x *
            (lead deg D C s K t (toLex (k, a)) f *
              wordEval deg C s K t [toLex (0, f), lower x, toLex (l + 1, b)]))
          = ∑ f : I, lead deg D C s K t (toLex (k, a)) f *
              (t x * wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hcomm := lead_commute (hP := hP) (hC := hC) (ht := ht) k a f x
        have hcomm' : t x * lead deg D C s K t (toLex (k, a)) f =
            sL f • (lead deg D C s K t (toLex (k, a)) f * t x) := by
          rw [hcomm]
          simp only [hsL_eq f]
        have hsw2 := wordEval_cons_swap (deg := deg) (C := C) hC.symm s K t
          (toLex (0, f)) (lower x) [toLex (l + 1, b)]
        have hsw2' : wordEval deg C s K t
            [toLex (0, f), lower x, toLex (l + 1, b)] =
            sfx f • wordEval deg C s K t
              [lower x, toLex (0, f), toLex (l + 1, b)] := by
          rw [hsw2]
          simp only [hsfx_eq f]
        calc sx • (t x * (lead deg D C s K t (toLex (k, a)) f *
              wordEval deg C s K t [toLex (0, f), lower x, toLex (l + 1, b)]))
            = sx • (sL f • (lead deg D C s K t (toLex (k, a)) f *
                (t x * wordEval deg C s K t
                  [toLex (0, f), lower x, toLex (l + 1, b)]))) := by
                congr 1
                calc t x * (lead deg D C s K t (toLex (k, a)) f *
                      wordEval deg C s K t [toLex (0, f), lower x, toLex (l + 1, b)])
                    = (t x * lead deg D C s K t (toLex (k, a)) f) *
                        wordEval deg C s K t
                          [toLex (0, f), lower x, toLex (l + 1, b)] := by
                        rw [mul_assoc]
                  _ = (sL f • (lead deg D C s K t (toLex (k, a)) f * t x)) *
                        wordEval deg C s K t
                          [toLex (0, f), lower x, toLex (l + 1, b)] := by
                        rw [hcomm']
                  _ = sL f • ((lead deg D C s K t (toLex (k, a)) f * t x) *
                        wordEval deg C s K t
                          [toLex (0, f), lower x, toLex (l + 1, b)]) := by
                        rw [smul_mul_assoc]
                  _ = sL f • (lead deg D C s K t (toLex (k, a)) f *
                        (t x * wordEval deg C s K t
                          [toLex (0, f), lower x, toLex (l + 1, b)])) := by
                        rw [mul_assoc]
          _ = sx • (sL f • (sfx f • (lead deg D C s K t (toLex (k, a)) f *
                (t x * wordEval deg C s K t
                  [lower x, toLex (0, f), toLex (l + 1, b)])))) := by
                congr 1
                congr 1
                rw [hsw2', mul_smul_comm, mul_smul_comm]
          _ = (sx * (sL f * sfx f)) • (lead deg D C s K t (toLex (k, a)) f *
                (t x * wordEval deg C s K t
                  [lower x, toLex (0, f), toLex (l + 1, b)])) := by
                rw [smul_smul, smul_smul, mul_assoc]
          _ = lead deg D C s K t (toLex (k, a)) f *
                (t x * wordEval deg C s K t
                  [lower x, toLex (0, f), toLex (l + 1, b)]) := by
                rw [hsign_prod f, one_smul]
      rw [hpos]
  have hBf : ∀ f : I,
      wordEval deg C s K t [toLex (0, one), toLex (0, f), toLex (l + 1, b)] +
        (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
          wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]) =
      -wordEval deg C s K t [toLex (0, f), toLex (l, b)] := by
    intro f
    have h := wordEval_string (hP := hP) (hC := hC) (ht := ht)
      [toLex (0, f), toLex (l + 1, b)] (by simp)
    simp only [List.length_cons, List.length_nil] at h
    rw [Fin.sum_univ_two] at h
    simpa [lower_toLex] using h
  have hX2 : wordEval deg C s K t (toLex (0, one) :: [toLex (k + 1, a), toLex (l + 1, b)]) +
      (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
        wordEval deg C s K t (lower x :: [toLex (k + 1, a), toLex (l + 1, b)])) =
      ∑ f, lead deg D C s K t (toLex (k, a)) f *
        wordEval deg C s K t [toLex (0, f), toLex (l, b)] := by
    have hsum1 :
        (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
          wordEval deg C s K t [lower x, toLex (k + 1, a), toLex (l + 1, b)])
        = ∑ x ∈ s, -∑ f, lead deg D C s K t (toLex (k, a)) f *
            (if (ofLex x).1 = 0 then 0 else t x *
              wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact hTx x
    have hsum2 :
        (∑ x ∈ s, -∑ f, lead deg D C s K t (toLex (k, a)) f *
            (if (ofLex x).1 = 0 then 0 else t x *
              wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]))
        = -∑ f, lead deg D C s K t (toLex (k, a)) f *
            (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
              wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]) := by
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
    calc wordEval deg C s K t (toLex (0, one) :: [toLex (k + 1, a), toLex (l + 1, b)]) +
          (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
            wordEval deg C s K t (lower x :: [toLex (k + 1, a), toLex (l + 1, b)]))
        = (-∑ f, lead deg D C s K t (toLex (k, a)) f *
              wordEval deg C s K t [toLex (0, one), toLex (0, f), toLex (l + 1, b)]) +
            (∑ x ∈ s, -∑ f, lead deg D C s K t (toLex (k, a)) f *
              (if (ofLex x).1 = 0 then 0 else t x *
                wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)])) := by
            rw [hTo, hsum1]
      _ = (-∑ f, lead deg D C s K t (toLex (k, a)) f *
              wordEval deg C s K t [toLex (0, one), toLex (0, f), toLex (l + 1, b)]) +
            (-∑ f, lead deg D C s K t (toLex (k, a)) f *
              (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
                wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)])) := by
            rw [hsum2]
      _ = -∑ f, lead deg D C s K t (toLex (k, a)) f *
            (wordEval deg C s K t [toLex (0, one), toLex (0, f), toLex (l + 1, b)] +
              ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x *
                wordEval deg C s K t [lower x, toLex (0, f), toLex (l + 1, b)]) := by
            simp only [mul_add]
            rw [Finset.sum_add_distrib, neg_add]
      _ = ∑ f, lead deg D C s K t (toLex (k, a)) f *
            wordEval deg C s K t [toLex (0, f), toLex (l, b)] := by
            simp_rw [hBf]
            simp_rw [mul_neg]
            rw [Finset.sum_neg_distrib, neg_neg]
  have hneg : -(wordEval deg C s K t [toLex (k, a), toLex (l + 1, b)] +
      wordEval deg C s K t [toLex (k + 1, a), toLex (l, b)]) =
      ∑ f, lead deg D C s K t (toLex (k, a)) f *
        wordEval deg C s K t [toLex (0, f), toLex (l, b)] := by
    rw [← hX, hX2]
  have := congrArg Neg.neg hneg
  simpa using this

theorem lead_one (f : I) : lead deg D C s K t (toLex (0, one)) f +
    (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else t x * lead deg D C s K t (lower x) f) =
    t (toLex (0, f)) := by
  classical
  let E : List (ℕ ×ₗ I) → B := wordEval deg C s K t
  have hstep : ∀ x : ℕ ×ₗ I,
      (if (ofLex x).1 = 0 then 0 else t x * lead deg D C s K t (lower x) f)
        = ∑ b, D f b *
            (if (ofLex x).1 = 0 then 0 else
              t x * E [lower x, toLex (0, b)]) := by
    intro x
    rw [lead_def]
    by_cases hx : (ofLex x).1 = 0
    · simp [hx]
    · simp only [hx, if_false]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc t x * (D f b * E [lower x, toLex (0, b)])
          = (t x * D f b) * E [lower x, toLex (0, b)] := by rw [mul_assoc]
        _ = (D f b * t x) * E [lower x, toLex (0, b)] := by
              rw [← hC.central_D f b (t x)]
        _ = D f b * (t x * E [lower x, toLex (0, b)]) := by rw [mul_assoc]
  rw [lead_def]
  simp_rw [hstep]
  have hcombine :
      (∑ b, D f b * E [toLex (0, one), toLex (0, b)]) +
        (∑ x ∈ s, ∑ b, D f b *
          (if (ofLex x).1 = 0 then 0 else t x * E [lower x, toLex (0, b)]))
      = ∑ b, D f b *
          (E [toLex (0, one), toLex (0, b)] +
            ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
              t x * E [lower x, toLex (0, b)]) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, Finset.mul_sum]
  rw [hcombine]
  have hstr : ∀ b : I,
      E [toLex (0, one), toLex (0, b)] +
        ∑ x ∈ s, (if (ofLex x).1 = 0 then 0 else
          t x * E [lower x, toLex (0, b)])
      = ∑ x ∈ s, (if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0) := by
    intro b
    exact wordEval_string_one (P := P) (hP := hP) (one := one) (deg := deg)
      (g := g) (D := D) (C := C) (hC := hC) (s := s) (K := K) (t := t) (ht := ht) b
  simp_rw [hstr]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcollapse : ∀ x ∈ s,
      (∑ b, D f b *
        (if (ofLex x).1 = 0 then t x * g (ofLex x).2 b else 0))
      = if x = toLex (0, f) then t x else 0 := by
    intro x _
    by_cases hx : (ofLex x).1 = 0
    · simp_rw [if_pos hx]
      have hinner : ∀ b : I,
          D f b * (t x * g (ofLex x).2 b) = t x * (g (ofLex x).2 b * D f b) := by
        intro b
        calc D f b * (t x * g (ofLex x).2 b)
            = (D f b * t x) * g (ofLex x).2 b := by rw [mul_assoc]
          _ = (t x * D f b) * g (ofLex x).2 b := by
                rw [hC.central_D f b (t x)]
          _ = t x * (D f b * g (ofLex x).2 b) := by rw [mul_assoc]
          _ = t x * (g (ofLex x).2 b * D f b) := by
                rw [hC.central_g (ofLex x).2 b (D f b)]
      simp_rw [hinner]
      rw [← Finset.mul_sum, hC.dual f (ofLex x).2]
      by_cases hf : f = (ofLex x).2
      · rw [if_pos hf, if_pos]
        · simp
        · have hof : ofLex x = (0, f) := Prod.ext hx hf.symm
          exact (toLex_ofLex x).symm.trans (congrArg toLex hof)
      · rw [if_neg hf, if_neg]
        · simp
        · intro h
          exact hf (congrArg (fun z => (ofLex z).2) h).symm
    · simp_rw [if_neg hx]
      have hxne : x ≠ toLex (0, f) := by
        intro h
        apply hx
        rw [h]
        simp
      rw [if_neg hxne]
      simp
  rw [Finset.sum_congr rfl hcollapse]
  by_cases hm : toLex (0, f) ∈ s
  · rw [Finset.sum_eq_single (toLex (0, f))]
    · simp
    · intro x _ hx
      rw [if_neg hx]
    · intro h
      exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [ht.supp _ hm]
    · intro x hx
      have hxne : x ≠ toLex (0, f) := fun h => hm (h ▸ hx)
      rw [if_neg hxne]

end Calculus

end HodgeAtoms.FormalRuling
