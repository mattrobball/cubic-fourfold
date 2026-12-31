module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finsupp.Multiset

public section

namespace HodgeAtoms

/-- A sum over the sorted word of a monomial is a sum over the variables with multiplicity. -/
private theorem sum_map_sort_toMultiset {I : Type*} [LinearOrder I] (m : I →₀ ℕ) (g : I → ℕ) :
    (m.toMultiset.sort.map g).sum = ∑ a ∈ m.support, m a * g a := by
  classical
  have h1 : (m.toMultiset.sort.map g).sum = (m.toMultiset.map g).sum := by
    conv_rhs => rw [← Multiset.sort_eq m.toMultiset (· ≤ ·)]
    rw [Multiset.map_coe, Multiset.sum_coe]
  rw [h1, Finset.sum_multiset_map_count, Finsupp.toFinset_toMultiset]
  exact Finset.sum_congr rfl fun a _ => by rw [Finsupp.count_toMultiset, smul_eq_mul]

/-- The number of letters of the sorted word of a monomial with a property is a sum over the
variables with multiplicity. -/
private theorem countP_sort_toMultiset {I : Type*} [LinearOrder I] (m : I →₀ ℕ) (q : I → Bool) :
    m.toMultiset.sort.countP q = ∑ a ∈ m.support, m a * if q a then 1 else 0 := by
  rw [← sum_map_sort_toMultiset]
  generalize m.toMultiset.sort = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih, add_comm]

/-- A sum over the indicator function of the variables of a monomial with a property. -/
private theorem sum_indicator_subtype {I : Type*} (p : I → Prop) [DecidablePred p] (s : Finset I)
    (h : {a // p a} → ℕ → ℕ) (h0 : ∀ a, h a 0 = 0) (k : I → ℕ) (hk : ∀ a : {a // p a}, h a 1 = k a) :
    (Finsupp.indicator ((s.filter p).subtype p) fun _ _ => 1).sum h =
      ∑ a ∈ s, if p a then k a else 0 := by
  refine (Finsupp.sum_indicator_index (fun _ => 1) (fun a _ => h0 a)).trans ?_
  refine (Finset.sum_congr rfl fun a _ => hk a).trans ?_
  rw [Finset.sum_subtype_eq_sum_filter k, Finset.filter_filter, ← Finset.sum_filter]
  exact Finset.sum_congr (Finset.filter_congr fun a _ => and_self_iff) fun _ _ => rfl

/-- The number of pairs of an odd variable of the first word and a smaller odd variable of the
second word is the Koszul exponent of the two sets of odd variables, if odd variables occur at
most once. -/
theorem monomialCrossCount_sort_eq_koszulExponent {I : Type*} [LinearOrder I] (p : I → Prop)
    [DecidablePred p] (w : I → ℤ) (hw : ∀ a, Odd (w a) ↔ p a) (U V : I →₀ ℕ)
    (hU : ∀ a, p a → U a ≤ 1) (hV : ∀ a, p a → V a ≤ 1) :
    monomialCrossCount w U.toMultiset.sort V.toMultiset.sort =
      TauCeti.koszulExponent (fun _ : {a // p a} => (1 : ZMod 2))
        (Finsupp.indicator ((U.support.filter p).subtype p) fun _ _ => 1)
        (Finsupp.indicator ((V.support.filter p).subtype p) fun _ _ => 1) := by
  rw [monomialCrossCount_def, sum_map_sort_toMultiset, TauCeti.koszulExponent_apply]
  refine Eq.symm ((sum_indicator_subtype p U.support _ (fun a => ?_)
    (fun a => ∑ b ∈ V.support, if p b then (if b < a then 1 else 0) else 0) fun a => ?_).trans ?_)
  · refine Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    rw [mul_zero, ite_self]
  · refine sum_indicator_subtype p V.support _ (fun b => ?_) (fun b => if b < a.1 then 1 else 0)
      fun b => ?_
    · rw [zero_mul, ite_self]
    · by_cases hb : b < a
      · rw [ite_eq_left ⟨hb, rfl, rfl⟩, ite_eq_left (show b.1 < a.1 from hb)]
      · rw [ite_eq_right fun h => hb h.1, ite_eq_right (show ¬ b.1 < a.1 from hb)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [countP_sort_toMultiset]
    by_cases hpa : p a
    · have ha1 : U a = 1 := le_antisymm (hU a hpa)
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha))
      rw [ite_eq_left hpa, ha1, one_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hpb : p b
      · have hb1 : V b = 1 := le_antisymm (hV b hpb)
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb))
        simp only [hb1, hw, hpa, hpb, true_and, decide_eq_true_eq, one_mul, if_true]
      · simp only [hw, hpb, false_and, and_false, decide_false, if_false, mul_zero,
          Bool.false_eq_true]
    · simp only [hw, hpa, false_and, decide_false, if_false, mul_zero, Finset.sum_const_zero,
        Bool.false_eq_true]

end HodgeAtoms
