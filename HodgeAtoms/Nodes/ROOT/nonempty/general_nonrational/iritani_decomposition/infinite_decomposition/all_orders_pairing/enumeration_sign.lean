module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Tactic

/-!
The sign that compares two orders of the odd bulk variables: the order of their numbers and the
order of the variables themselves.
-/

public section

namespace HodgeAtoms

/-- The Koszul sign of an increasing list of odd labels, mapped to another ordered set, is given
by the number of pairs whose order is reversed. -/
private theorem bulkKoszulSign_map_get {I J : Type*} [LinearOrder I] [LinearOrder J] (w : J → ℤ)
    (φ : I → J) (l : List I) (hl : l.Pairwise (· < ·)) (hw : ∀ i ∈ l, Odd (w (φ i))) :
    bulkKoszulSign w (l.map φ).get =
      (-1) ^ ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, (if i < j ∧ φ j < φ i then 1 else 0) := by
  induction l with
  | nil => simpa using bulkKoszulSign_empty w _
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.pairwise_cons.mp hl
    have hnod : l.Nodup := hl'.imp fun h => ne_of_lt h
    have hxl : x ∉ l.toFinset := fun h => lt_irrefl x (hx x (List.mem_toFinset.mp h))
    have hsucc : bulkKoszulSign w (φ x :: l.map φ).get =
        (-1) ^ ((l.map φ).countP fun y => decide (Odd (w (φ x)) ∧ Odd (w y) ∧ y < φ x)) *
          bulkKoszulSign w (l.map φ).get := by
      have h := bulkKoszulSign_succ w (φ x :: l.map φ).get
      have h1 : (fun i => (φ x :: l.map φ).get (Fin.succ i)) = (l.map φ).get :=
        funext fun i => by simp
      have h0 : (φ x :: l.map φ).get 0 = φ x := by simp
      rw [h1, h0] at h
      simpa [List.ofFn_get] using h
    have hcount : ((l.map φ).countP fun y => decide (Odd (w (φ x)) ∧ Odd (w y) ∧ y < φ x)) =
        ∑ j ∈ l.toFinset, (if x < j ∧ φ j < φ x then 1 else 0) := by
      have hgen : ∀ (p : J → Bool) (L : List I),
          (L.map φ).countP p = (L.map fun j => if p (φ j) then 1 else 0).sum := by
        intro p L
        induction L with
        | nil => simp
        | cons a L ih => simp [List.countP_cons, ih, add_comm]
      rw [hgen, ← List.sum_toFinset _ hnod]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := List.mem_toFinset.mp hj
      have h1 := hw x List.mem_cons_self
      have h2 := hw j (List.mem_cons_of_mem _ hj')
      simp [h1, h2, hx j hj']
    rw [List.map_cons, hsucc, ih hl' fun i hi => hw i (List.mem_cons_of_mem _ hi), hcount, ← pow_add,
      List.toFinset_cons, Finset.sum_insert hxl]
    congr 1
    congr 1
    · rw [Finset.sum_insert hxl]
      simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert hxl]
      have h1 : ¬ i < x := not_lt.mpr (hx i (List.mem_toFinset.mp hi)).le
      simp [h1]

/-- The reversed pairs of a disjoint union, counted modulo two. -/
private theorem reversed_pairs_union {I J : Type*} [LinearOrder I] [LinearOrder J]
    (φ : I → J) (hφ : Function.Injective φ) (s t : Finset I) (hst : Disjoint s t) :
    (-1 : ℤ) ^ (∑ i ∈ s ∪ t, ∑ j ∈ s ∪ t, (if i < j ∧ φ j < φ i then 1 else 0)) *
        (-1) ^ (∑ i ∈ s, ∑ j ∈ t, if j < i then 1 else 0) =
      (-1) ^ (∑ i ∈ s, ∑ j ∈ s, (if i < j ∧ φ j < φ i then 1 else 0)) *
        (-1) ^ (∑ i ∈ t, ∑ j ∈ t, (if i < j ∧ φ j < φ i then 1 else 0)) *
        (-1) ^ (∑ i ∈ s, ∑ j ∈ t, if φ j < φ i then 1 else 0) := by
  let R (i j : I) : ℕ := if i < j ∧ φ j < φ i then 1 else 0
  have hpair : ∀ i ∈ s, ∀ j ∈ t, R i j + R j i + (if j < i then 1 else 0) +
      (if φ j < φ i then 1 else 0) = 2 * (if φ j < φ i then 1 else 0 : ℕ) +
        2 * (if j < i ∧ φ i < φ j then 1 else 0) := by
    intro i hi j hj
    have hne : i ≠ j := fun h => Finset.disjoint_left.mp hst hi (h ▸ hj)
    have hne' : φ i ≠ φ j := fun h => hne (hφ h)
    simp only [R]
    rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hne' with h' | h' <;>
      simp [h, h', not_lt.mpr h.le, not_lt.mpr h'.le]
  have hsum : (∑ i ∈ s ∪ t, ∑ j ∈ s ∪ t, R i j) + (∑ i ∈ s, ∑ j ∈ t, if j < i then 1 else 0) +
      (∑ i ∈ s, ∑ j ∈ t, if φ j < φ i then 1 else 0) =
      (∑ i ∈ s, ∑ j ∈ s, R i j) + (∑ i ∈ t, ∑ j ∈ t, R i j) +
        2 * ∑ i ∈ s, ∑ j ∈ t, ((if φ j < φ i then 1 else 0 : ℕ) +
          (if j < i ∧ φ i < φ j then 1 else 0)) := by
    have hswap : ∑ i ∈ t, ∑ j ∈ s, R i j = ∑ i ∈ s, ∑ j ∈ t, R j i := Finset.sum_comm
    have h2 : ∑ i ∈ s, ∑ j ∈ t, (R i j + R j i + (if j < i then 1 else 0) +
        (if φ j < φ i then 1 else 0)) = 2 * ∑ i ∈ s, ∑ j ∈ t,
          ((if φ j < φ i then 1 else 0 : ℕ) + (if j < i ∧ φ i < φ j then 1 else 0)) := by
      simp only [Finset.mul_sum, mul_add]
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpair i hi j hj
    simp only [Finset.sum_add_distrib] at h2
    rw [Finset.sum_union hst]
    simp only [Finset.sum_union hst, Finset.sum_add_distrib]
    rw [hswap]
    omega
  have hkey := congrArg (fun n : ℕ => (-1 : ℤ) ^ n) hsum
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at hkey
  have hsq : ∀ n : ℕ, ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]; norm_num
  change (-1 : ℤ) ^ (∑ i ∈ s ∪ t, ∑ j ∈ s ∪ t, R i j) * _ = (-1) ^ (∑ i ∈ s, ∑ j ∈ s, R i j) *
    (-1) ^ (∑ i ∈ t, ∑ j ∈ t, R i j) * _
  rw [← hkey, mul_assoc _ _ ((-1 : ℤ) ^ _), hsq, mul_one]

/-- The sign of the sorted odd variables of a product of two bulk monomials, read in the order of
the variables instead of the order of their numbers. -/
theorem bulkKoszulSign_sort_union {I J : Type*} [LinearOrder I] [LinearOrder J] (w : J → ℤ)
    (φ : I → J) (hφ : Function.Injective φ) (s t u : Finset I) (hst : Disjoint s t)
    (hu : ∀ i, i ∈ u ↔ i ∈ s ∨ i ∈ t) (hw : ∀ i, Odd (w (φ i))) :
    bulkKoszulSign w ((u.sort (· ≤ ·)).map φ).get *
        (-1) ^ (∑ i ∈ s, ∑ j ∈ t, if j < i then 1 else 0) =
      bulkKoszulSign w ((s.sort (· ≤ ·)).map φ).get * bulkKoszulSign w ((t.sort (· ≤ ·)).map φ).get *
        (-1) ^ (∑ i ∈ s, ∑ j ∈ t, if φ j < φ i then 1 else 0) := by
  obtain rfl : u = s ∪ t := Finset.ext fun i => (hu i).trans Finset.mem_union.symm
  have h : ∀ u : Finset I, bulkKoszulSign w ((u.sort (· ≤ ·)).map φ).get =
      (-1) ^ ∑ i ∈ u, ∑ j ∈ u, (if i < j ∧ φ j < φ i then 1 else 0) := by
    intro u
    have h1 := bulkKoszulSign_map_get w φ (u.sort (· ≤ ·)) (Finset.sortedLT_sort u).pairwise
      fun i _ => hw i
    rwa [Finset.sort_toFinset] at h1
  rw [h, h, h]
  exact reversed_pairs_union φ hφ s t hst

variable {J : Type*} [LinearOrder J] (d : {a : ℕ // 0 < a} → ℕ) (e : {a : ℕ // 0 < a} ≃ J)

/-- Comparison of the signs of a product of two bulk monomials: the sign from the numbers of the
odd variables, and the sign from sorting the product of the two sorted words. -/
theorem enumerationSign_mul (θ : J → ℤ) (hθ : ∀ n, Odd (θ (e n)) ↔ Odd (d n))
    (ν ν₁ ν₂ : ({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) × Finset {a : {a : ℕ // 0 < a} // Odd (d a)})
    (h : (ν₁.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν₁.2, Finsupp.single (e n.val) 1) +
        (ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1) =
      ν.1.sum (fun n m => Finsupp.single (e n.val) m) + ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) :
    bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get * oddMonomialSign d ν₁.2 ν₂.2 =
      bulkKoszulSign θ ((ν₁.2.sort (· ≤ ·)).map (fun n => e n.val)).get *
        bulkKoszulSign θ ((ν₂.2.sort (· ≤ ·)).map (fun n => e n.val)).get *
        bulkKoszulSign θ
          ((ν₁.1.sum (fun n m => Finsupp.single (e n.val) m) +
              ∑ n ∈ ν₁.2, Finsupp.single (e n.val) 1).toMultiset.sort (· ≤ ·) ++
            (ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
              ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1).toMultiset.sort (· ≤ ·)).get := by
  classical
  obtain ⟨-, h2, h3⟩ := (enumerationExponent_add_eq_iff d e ν ν₁ ν₂).mp h
  have hdis : Disjoint ν₁.2 ν₂.2 := h3 ▸ Finset.disjoint_sdiff
  have huni : ∀ i, i ∈ ν.2 ↔ i ∈ ν₁.2 ∨ i ∈ ν₂.2 := fun i => by
    rw [h3, Finset.mem_sdiff]
    exact ⟨fun hi => (em (i ∈ ν₁.2)).imp_right fun hn => ⟨hi, hn⟩,
      fun hi => hi.elim (fun hi => h2 hi) fun hi => hi.1⟩
  have hodd : ∀ n : {a : {a : ℕ // 0 < a} // Odd (d a)}, Odd (θ (e n.val)) :=
    fun n => (hθ n.val).mpr n.2
  have heven : ∀ n : {a : {a : ℕ // 0 < a} // Even (d a)}, ¬ Odd (θ (e n.val)) :=
    fun n hn => Nat.not_odd_iff_even.mpr n.2 ((hθ n.val).mp hn)
  -- The sign in the order of the numbers.
  have hs : oddMonomialSign d ν₁.2 ν₂.2 =
      (-1) ^ (∑ i ∈ ν₁.2, ∑ j ∈ ν₂.2, if j < i then 1 else 0) := by
    rw [oddMonomialSign_def, TauCeti.koszulExponent_apply]
    congr 1
    rw [Finsupp.sum_indicator_index (fun _ => (1 : ℕ)) fun i _ => by simp [Finsupp.sum]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_indicator_index (fun _ => (1 : ℕ)) fun j _ => by simp]
    exact Finset.sum_congr rfl fun j _ => by simp
  -- The sign in the order of the variables.
  have hc : bulkCrossExp θ
      (ν₁.1.sum (fun n m => Finsupp.single (e n.val) m) + ∑ n ∈ ν₁.2, Finsupp.single (e n.val) 1)
      (ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) + ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1) =
      ∑ i ∈ ν₁.2, ∑ j ∈ ν₂.2, if e j.val < e i.val then 1 else 0 := by
    have hin : ∀ j : J, ((ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1).sum fun k nk =>
          if Odd (θ j) ∧ Odd (θ k) ∧ k < j then nk else 0) =
        ∑ i ∈ ν₂.2, if Odd (θ j) ∧ e i.val < j then 1 else 0 := by
      intro j
      have h0 := enumerationExponent_sum d e
        (fun k => if Odd (θ j) ∧ Odd (θ k) ∧ k < j then 1 else 0) ν₂
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
      rw [h0]
      have h4 : (ν₂.1.sum fun n m =>
          if Odd (θ j) ∧ Odd (θ (e n.val)) ∧ e n.val < j then m else 0) = 0 :=
        Finset.sum_eq_zero fun n _ => ite_eq_right fun hn => heven n hn.2.1
      rw [h4, zero_add]
      exact Finset.sum_congr rfl fun i _ => by simp [hodd i]
    rw [bulkCrossExp_def]
    have h0 := enumerationExponent_sum d e
      (fun j => ∑ i ∈ ν₂.2, if Odd (θ j) ∧ e i.val < j then 1 else 0) ν₁
    simp only [smul_eq_mul] at h0
    refine (Finsupp.sum_congr fun j _ => by rw [hin j]).trans (h0.trans ?_)
    have h4 : (ν₁.1.sum fun n m => m * ∑ i ∈ ν₂.2,
        if Odd (θ (e n.val)) ∧ e i.val < e n.val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun n _ => by simp [heven n]
    rw [h4, zero_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [hodd i]
  rw [bulkKoszulSign_sort_append, hc, hs]
  exact bulkKoszulSign_sort_union θ (fun n : {a : {a : ℕ // 0 < a} // Odd (d a)} => e n.val)
    (e.injective.comp Subtype.val_injective) ν₁.2 ν₂.2 ν.2 hdis huni hodd

/-- The parity of the weight of a bulk monomial is the number of its odd variables. -/
theorem even_enumerationExponent_weight_sub_card (θ : J → ℤ) (hθ : ∀ n, Odd (θ (e n)) ↔ Odd (d n))
    (ν : ({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) × Finset {a : {a : ℕ // 0 < a} // Odd (d a)}) :
    Even ((ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (e n.val) 1).sum (fun j m => (m : ℤ) * θ j) - (ν.2.card : ℤ)) := by
  have h0 := enumerationExponent_sum d e θ ν
  simp only [nsmul_eq_mul] at h0
  have h1 : (∑ n ∈ ν.2, θ (e n.val)) - (ν.2.card : ℤ) = ∑ n ∈ ν.2, (θ (e n.val) - 1) := by
    simp
  rw [h0, add_sub_assoc, h1]
  refine Even.add (Finset.even_sum _ fun n _ => ?_) (Finset.even_sum _ fun n _ => ?_)
  · refine Even.mul_left (Int.not_odd_iff_even.mp fun hn => ?_) _
    exact Nat.not_odd_iff_even.mpr n.2 ((hθ n.val).mp hn)
  · exact ((hθ n.val).mpr n.2).sub_odd odd_one

/-- The sign of the pairing of all orders agrees with the sign of the product of two bulk
monomials in the completion, together with the sign of moving a class past the odd variables. -/
theorem pairingSign_mul_enumerationSign (θ : J → ℤ) (hθ : ∀ n, Odd (θ (e n)) ↔ Odd (d n))
    (ν ν₁ ν₂ : ({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) × Finset {a : {a : ℕ // 0 < a} // Odd (d a)})
    (h : (ν₁.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν₁.2, Finsupp.single (e n.val) 1) +
        (ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1) =
      ν.1.sum (fun n m => Finsupp.single (e n.val) m) + ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (u : ℤ) (z δ : ℕ) (hu : u = 2 * z + δ) :
    ((bulkKoszulSign θ
          ((ν₁.1.sum (fun n m => Finsupp.single (e n.val) m) +
              ∑ n ∈ ν₁.2, Finsupp.single (e n.val) 1).toMultiset.sort (· ≤ ·) ++
            (ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
              ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1).toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (-1 : ℂ) ^ ((ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1).sum (fun j m => (m : ℤ) * θ j) * u) *
        (((bulkKoszulSign θ ((ν₁.2.sort (· ≤ ·)).map (fun n => e n.val)).get : ℤ) : ℂ) *
          ((bulkKoszulSign θ ((ν₂.2.sort (· ≤ ·)).map (fun n => e n.val)).get : ℤ) : ℂ)) =
      ((bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => e n.val)).get : ℤ) : ℂ) *
        (oddMonomialSign d ν₁.2 ν₂.2 : ℂ) * (-1 : ℂ) ^ (δ * ν₂.2.card) := by
  have hsign := congrArg (Int.cast : ℤ → ℂ) (enumerationSign_mul d e θ hθ ν ν₁ ν₂ h)
  push_cast at hsign
  obtain ⟨c, hc⟩ := even_enumerationExponent_weight_sub_card d e θ hθ ν₂
  have hpow : ∀ a : ℤ, a - (ν₂.2.card : ℤ) = c + c →
      (-1 : ℂ) ^ (a * u) = (-1 : ℂ) ^ (δ * ν₂.2.card) := by
    intro a ha
    have hau : a * u = ((δ * ν₂.2.card : ℕ) : ℤ) + 2 * (ν₂.2.card * z + c * u) := by
      have ha' : a = ν₂.2.card + 2 * c := by linarith
      subst ha' hu
      push_cast
      ring
    rw [hau, zpow_add₀ (by norm_num), zpow_natCast, zpow_mul]
    norm_num
  rw [hpow _ hc]
  linear_combination -(-1 : ℂ) ^ (δ * ν₂.2.card) * hsign

end HodgeAtoms
