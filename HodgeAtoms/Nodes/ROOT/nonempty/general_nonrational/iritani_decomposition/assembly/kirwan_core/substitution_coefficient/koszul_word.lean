module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.def.iritani.chamber_bulk_coefficient.chamber_series
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Bind

/-!
Sorting a word in elements that commute up to the Koszul sign.
-/

public noncomputable section

open scoped BigOperators

set_option quotPrecheck false

namespace HodgeAtoms

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- Let `f a` be elements of a ring which commute up to the Koszul sign of the weights `w`. The product
of the even powers in the order of the numbering followed by the odd elements in the order of the
numbering is the Koszul sign of the odd word times the product in the order of `J`. -/
theorem bulkWord_eq_koszulSign_smul_sorted {B J : Type} [Ring B] [LinearOrder J]
    {d : {n : ℕ // 0 < n} → ℕ} (enum : {n : ℕ // 0 < n} ≃ J) (w : J → ℤ)
    (hw : ∀ n, Odd (w (enum n)) ↔ Odd (d n)) (f : J → B)
    (hf : ∀ a b, f a * f b = (if Odd (w a) ∧ Odd (w b) then (-1 : ℤ) else 1) • (f b * f a))
    (ν : Idx[d]) (m : J →₀ ℕ)
    (hm : m = ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
      ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) :
    (ν.1.support.sort.map fun a => f (enum a.val) ^ ν.1 a).prod *
        (ν.2.sort.map fun a => f (enum a.val)).prod =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        (m.support.sort.map fun a => f a ^ m a).prod := by
  -- The general sorting lemma: a word in `J` reorders into its `insertionSort` at the cost of
  -- its Koszul sign.
  have step1 : ∀ l : List J, (l.map f).prod =
      bulkKoszulSign w l.get • ((l.insertionSort (· ≤ ·)).map f).prod := by
    intro l
    induction l with
    | nil => simp [bulkKoszulSign_empty]
    | cons x t ih =>
      rw [List.map_cons, List.prod_cons, ih, mul_smul_comm,
        koszul_mul_prod_orderedInsert w f hf x (t.insertionSort (· ≤ ·))
          (List.pairwise_insertionSort (· ≤ ·) t), smul_smul, List.insertionSort_cons]
      have hsign : bulkKoszulSign w (x :: t).get =
          bulkKoszulSign w t.get * (-1 : ℤ) ^
            (t.countP fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x)) := by
        have hℓ := bulkKoszulSign_succ w (m := t.length) (x :: t).get
        have hτ : (fun i : Fin t.length => (x :: t).get i.succ) = t.get := by
          funext i
          exact List.get_cons_succ'
        have hof : List.ofFn (fun i : Fin t.length => (x :: t).get i.succ) = t := by
          rw [hτ]
          exact List.ofFn_get t
        have h0 : (x :: t).get (0 : Fin (t.length + 1)) = x := List.get_cons_zero
        rw [hℓ, h0, hof, hτ]
        exact mul_comm _ _
      have hcount : (t.insertionSort (· ≤ ·)).countP
          (fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x))
          = t.countP fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x) :=
        (List.perm_insertionSort (· ≤ ·) t).countP_eq _
      rw [hsign, hcount]
  -- The product of a word that repeats letters in blocks is the product of the powers.
  have hreplE : ∀ (L : List {n // Even (d n)}) (h : {n // Even (d n)} → J) (k : {n // Even (d n)} → ℕ),
      ((L.flatMap fun a => List.replicate (k a) (h a)).map f).prod =
        (L.map fun a => f (h a) ^ k a).prod := by
    intro L h k
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]
  have hreplJ : ∀ (L : List J) (k : J → ℕ),
      ((L.flatMap fun a => List.replicate (k a) a).map f).prod =
        (L.map fun a => f a ^ k a).prod := by
    intro L k
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]
  -- The multiset of letters of `m` is the even powers word plus the odd word.
  have hmult : m.toMultiset =
      ν.1.support.sum (fun a => Multiset.replicate (ν.1 a) (enum a.val)) +
        ν.2.sum fun n => ({enum n.val} : Multiset J) := by
    conv_lhs => rw [hm]
    show Finsupp.toMultiset
        (∑ n ∈ ν.1.support, Finsupp.single (enum n.val) (ν.1 n)
          + ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) = _
    rw [Finsupp.toMultiset_add, Finsupp.toMultiset_sum, Finsupp.toMultiset_sum]
    simp only [Finsupp.toMultiset_single, Multiset.nsmul_singleton, Multiset.replicate_one]
  have hEA : (((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val)
          : List J) : Multiset J) =
      ν.1.support.sum fun a => Multiset.replicate (ν.1 a) (enum a.val) := by
    have h1 := Multiset.coe_bind (ν.1.support.sort (· ≤ ·))
      (fun a => List.replicate (ν.1 a) (enum a.val))
    rw [← h1, Finset.sort_eq]
    simp_rw [Multiset.coe_replicate]
    rfl
  have hO : (((ν.2.sort.map fun a => enum a.val : List J) : Multiset J)) =
      ν.2.sum fun n => ({enum n.val} : Multiset J) := by
    show Multiset.map (fun a => enum a.val) (ν.2.sort : Multiset {n // Odd (d n)}) =
      ν.2.sum fun n => ({enum n.val} : Multiset J)
    rw [Finset.sort_eq]
    show Multiset.map (fun a => enum a.val) ν.2.val = ν.2.val.bind (fun n => {enum n.val})
    exact (Multiset.bind_singleton _ _).symm
  have hWcoe : (((m.support.sort (· ≤ ·)).flatMap fun a => List.replicate (m a) a
          : List J) : Multiset J) = m.toMultiset := by
    have h1 := Multiset.coe_bind (m.support.sort (· ≤ ·)) (fun a => List.replicate (m a) a)
    rw [← h1, Finset.sort_eq]
    simp_rw [Multiset.coe_replicate]
    rw [Finsupp.toMultiset_apply]
    have step : (m.support.val.map fun a => (m a) • ({a} : Multiset J)).sum
        = m.sum fun a n => n • ({a} : Multiset J) := rfl
    have step2 : m.support.val.bind (fun a => Multiset.replicate (m a) a)
        = (m.support.val.map fun a => Multiset.replicate (m a) a).sum := rfl
    have hss : (m.support.val.map fun a => Multiset.replicate (m a) a)
        = m.support.val.map fun a => (m a) • ({a} : Multiset J) := by
      congr 1
      funext a
      exact (Multiset.nsmul_singleton a (m a)).symm
    rw [step2, hss, step]
  -- Every element of the even word has even weight; every element of the odd word has odd weight.
  have hAfilt : ((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val)).filter
      (fun a => Odd (w a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨a, _ha, hx⟩ := hx
    rw [List.mem_replicate] at hx
    obtain ⟨_hn, rfl⟩ := hx
    have hne : ¬ Odd (w (enum a.val)) :=
      fun hodd => (Nat.not_odd_iff_even.mpr a.2) ((hw a.val).mp hodd)
    exact fun h => hne (of_decide_eq_true h)
  have hOfilt : (ν.2.sort.map fun a => enum a.val).filter (fun a => Odd (w a)) =
      ν.2.sort.map fun a => enum a.val := by
    rw [List.filter_eq_self]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨a, _ha, rfl⟩ := hx
    exact decide_eq_true ((hw a.val).mpr a.2)
  have hfilt : (((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val).filter (fun a => Odd (w a)) =
      ν.2.sort.map fun a => enum a.val := by
    rw [List.filter_append, hAfilt, hOfilt, List.nil_append]
  have hsign : bulkKoszulSign w
      (((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val).get =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get := by
    rw [bulkKoszulSign_filter_odd w, hfilt]
  -- The whole word, as a multiset, is the multiset of `m`.
  have hlcoe : ((((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val : List J) : Multiset J) = m.toMultiset := by
    show (((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val)
            : List J) : Multiset J)
        + ((ν.2.sort.map fun a => enum a.val : List J) : Multiset J) = m.toMultiset
    rw [hEA, hO]
    exact hmult.symm
  have hperm : List.Perm (((ν.1.support.sort (· ≤ ·)).flatMap fun a =>
        List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val)
      ((m.support.sort (· ≤ ·)).flatMap fun a => List.replicate (m a) a) :=
    Multiset.coe_eq_coe.mp (hlcoe.trans hWcoe.symm)
  have hpairW : List.Pairwise (· ≤ ·)
      ((m.support.sort (· ≤ ·)).flatMap fun a => List.replicate (m a) a) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    refine (Finset.pairwise_sort _ (· ≤ ·)).imp fun {a b} hab x hx y hy => ?_
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hab
  have hWlist : (((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val).insertionSort (· ≤ ·) =
      (m.support.sort (· ≤ ·)).flatMap fun a => List.replicate (m a) a :=
    List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _) hpairW
      ((List.perm_insertionSort (· ≤ ·) _).trans hperm)
  have hWprod : (((m.support.sort (· ≤ ·)).flatMap fun a => List.replicate (m a) a).map f).prod =
      ((m.support.sort (· ≤ ·)).map fun a => f a ^ m a).prod :=
    hreplJ (m.support.sort (· ≤ ·)) m
  have hprod : ((((ν.1.support.sort (· ≤ ·)).flatMap fun a => List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val).map f).prod =
      ((ν.1.support.sort (· ≤ ·)).map fun a => f (enum a.val) ^ ν.1 a).prod *
        (ν.2.sort.map fun a => f (enum a.val)).prod := by
    rw [List.map_append, List.prod_append]
    congr 1
    · exact hreplE _ (fun a => enum a.val) (fun a => ν.1 a)
    · rw [List.map_map]
      rfl
  have hfinal := step1 (((ν.1.support.sort (· ≤ ·)).flatMap fun a =>
        List.replicate (ν.1 a) (enum a.val))
        ++ ν.2.sort.map fun a => enum a.val)
  rw [hprod, hsign, hWlist, hWprod] at hfinal
  exact hfinal

end HodgeAtoms

