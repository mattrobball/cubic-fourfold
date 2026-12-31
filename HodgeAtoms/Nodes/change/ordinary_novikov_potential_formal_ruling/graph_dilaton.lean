module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.operators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lex

public section

open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR

/-- The negative-mode graph identity: the dual-basis contraction of the dilaton relation
recovers the negative mode of the dilaton-shifted unit letter plus the insertion of `t`. -/
theorem finiteLoop_graph_dilaton
    {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]
    {P : ZMod 2 → AddSubgroup B} (hP : IsSuperParity P)
    {one : I} {deg : I → ℕ} {g D : I → I → B} {C : List (ℕ ×ₗ I) → B}
    (hC : WordRelations one deg g D C) {s : Finset (ℕ ×ₗ I)} {K : ℕ}
    {t : ℕ ×ₗ I → B} (ht : FinitePoint P deg s K t)
    (n : ℤ) (hn : n < 0) (b : I) :
    (∑ c : I, D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
        wordEval deg C s K t [toLex (((-n - 1).toNat), c)])) =
      TLetter deg D C s K t 1 one n b +
        ∑ x ∈ s, t x * TLetter deg D C s K t (ofLex x).1 (ofLex x).2 n b := by
  classical
  have hdil : ∀ c : I,
      wordEval deg C s K t [toLex (((-n - 1).toNat), c)] =
        wordEval deg C s K t [toLex (1, one), toLex (((-n - 1).toNat), c)] +
          ∑ x ∈ s, t x *
            wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)] := by
    intro c
    exact wordEval_dilaton (hP := hP) (hC := hC) (ht := ht)
      (toLex (((-n - 1).toNat), c))
  have hterm : ∀ c : I,
      D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
        wordEval deg C s K t [toLex (((-n - 1).toNat), c)]) =
      D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
        wordEval deg C s K t [toLex (1, one), toLex (((-n - 1).toNat), c)]) +
      ∑ x ∈ s, t x * (D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
        wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)])) := by
    intro c
    rw [hdil c, smul_add, mul_add]
    congr 1
    rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          (D c b * (t x * wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)]))
        = ((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            ((D c b * t x) * wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)]) := by
            rw [mul_assoc]
      _ = ((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            ((t x * D c b) * wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)]) := by
            rw [hC.central_D c b (t x)]
      _ = ((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            (t x * (D c b * wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)])) := by
            rw [mul_assoc]
      _ = t x * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            (D c b * wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)])) := by
            rw [mul_smul_comm]
      _ = t x * (D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
            wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)])) := by
            congr 1
            rw [mul_smul_comm]
  have hfirst :
      (∑ c : I, D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
        wordEval deg C s K t [toLex (1, one), toLex (((-n - 1).toNat), c)])) =
      TLetter deg D C s K t 1 one n b := by
    exact (TLetter_apply_neg (deg := deg) (D := D) (C := C) (s := s) (K := K)
      (t := t) 1 one n hn b).symm
  calc (∑ c : I, D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
        wordEval deg C s K t [toLex (((-n - 1).toNat), c)]))
      = ∑ c : I, (D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [toLex (1, one), toLex (((-n - 1).toNat), c)]) +
        ∑ x ∈ s, t x * (D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)]))) := by
          refine Finset.sum_congr rfl fun c _ => hterm c
    _ = (∑ c : I, D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [toLex (1, one), toLex (((-n - 1).toNat), c)])) +
        ∑ c : I, ∑ x ∈ s, t x * (D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)])) := by
          rw [Finset.sum_add_distrib]
    _ = TLetter deg D C s K t 1 one n b +
        ∑ x ∈ s, ∑ c : I, t x * (D c b * (((-1 : ℤ) ^ (((-n - 1).toNat) + deg c)) •
          wordEval deg C s K t [x, toLex (((-n - 1).toNat), c)])) := by
          rw [hfirst, Finset.sum_comm]
    _ = TLetter deg D C s K t 1 one n b +
        ∑ x ∈ s, t x * TLetter deg D C s K t (ofLex x).1 (ofLex x).2 n b := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [TLetter_apply_neg (deg := deg) (D := D) (C := C) (s := s) (K := K)
            (t := t) (ofLex x).1 (ofLex x).2 n hn b]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hx : toLex ((ofLex x).1, (ofLex x).2) = x := toLex_ofLex x
          rw [hx]

end HodgeAtoms.FormalRuling
