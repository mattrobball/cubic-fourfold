module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The number of odd letters of a word has the parity of the sum of the degrees. -/
theorem word_countP_odd_parity {J : Type*} (deg : J → ℕ) (w : List J) :
    Even (w.countP fun j => decide (deg j % 2 = 1)) ↔ Even (w.map deg).sum := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, Nat.even_add, Nat.even_add, ih]
    by_cases h : deg j % 2 = 1
    · have h' : ¬ Even (deg j) := by rw [Nat.even_iff]; omega
      simp [h, h']
    · have h' : Even (deg j) := by rw [Nat.even_iff]; omega
      simp [h, h']

/-- The number of odd letters of a word is the sum of the numbers for a set of positions and for its
complement. -/
theorem word_countP_split {J : Type*} (odd : J → Bool) (w : List J) (U : Finset (Fin w.length)) :
    ((U.sort (· ≤ ·)).map w.get).countP odd + ((Uᶜ.sort (· ≤ ·)).map w.get).countP odd =
      w.countP odd := by
  have hp : (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).Perm (List.finRange w.length) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr fun i => ?_
    · refine List.Nodup.append (Finset.sort_nodup _ _) (Finset.sort_nodup _ _) ?_
      intro i hi hi'
      rw [Finset.mem_sort] at hi hi'
      exact (Finset.mem_compl.mp hi') hi
    · simp only [List.mem_append, Finset.mem_sort, Finset.mem_compl, List.mem_finRange, iff_true]
      exact em _
  rw [← List.countP_append, ← List.map_append, (hp.map w.get).countP_eq]
  congr 1
  exact List.map_get_finRange w

/-- The signs of the bulk expansion agree with the signs of the ordered recursion: both sides are the
same number up to a power of `-1`, and the two exponents have the same parity. -/
theorem word_split_signs {R : Type*} [CommRing R] {J : Type*} (deg : J → ℕ) (u v : List J)
    (na nb ow : ℕ) (s : ℤ) (F : R)
    (hw : (u.countP fun j => decide (deg j % 2 = 1)) +
      (v.countP fun j => decide (deg j % 2 = 1)) = ow) :
    (((-1 : ℤ) ^ (nb * (v.map deg).sum) * s : ℤ) : R) * ((-1 : R) ^ (na * ow) * F) =
      (((-1 : ℤ) ^ ((u.countP fun j => decide (deg j % 2 = 1)) *
          (v.countP fun j => decide (deg j % 2 = 1))) * s : ℤ) : R) *
        ((-1 : R) ^ ((na + (u.map deg).sum) * (v.countP fun j => decide (deg j % 2 = 1))) *
          ((-1 : R) ^ (na * (u.countP fun j => decide (deg j % 2 = 1))) *
            ((-1 : R) ^ (nb * (v.countP fun j => decide (deg j % 2 = 1))) * F))) := by
  have hu := word_countP_odd_parity deg u
  have hv := word_countP_odd_parity deg v
  subst hw
  generalize (u.countP fun j => decide (deg j % 2 = 1)) = p at *
  generalize (v.countP fun j => decide (deg j % 2 = 1)) = q at *
  generalize (u.map deg).sum = p' at *
  generalize (v.map deg).sum = q' at *
  have sign : (-1 : R) ^ (nb * q' + na * (p + q)) =
      (-1 : R) ^ (p * q + ((na + p') * q + (na * p + nb * q))) := by
    apply neg_one_pow_congr
    simp only [Nat.even_add, Nat.even_mul]
    rw [← hu, ← hv]
    tauto
  rw [pow_add, pow_add, pow_add, pow_add] at sign
  push_cast
  linear_combination (s : R) * F * sign

end HodgeAtoms
