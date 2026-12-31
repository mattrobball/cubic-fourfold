module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort

public section

open scoped Classical

namespace HodgeAtoms

/-- Cross exponent of the Koszul sign between two bulk monomials: the number of pairs
`(j, k)` with `k < j`, both labels odd for `theta`, weighted by the exponents. -/
noncomputable def bulkCrossExp {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₂ : J →₀ ℕ) : ℕ :=
  m₁.sum fun j n => n * (m₂.sum fun k nk => if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0)

/-- The Koszul sign of a sorted bulk word is `1`. -/
theorem bulkKoszulSign_sort_get {J : Type*} [LinearOrder J] (theta : J → ℤ) (m : J →₀ ℕ) :
    bulkKoszulSign theta (m.toMultiset.sort (· ≤ ·)).get = 1 := by
  have hmono : ∀ a b : Fin (m.toMultiset.sort (· ≤ ·)).length,
      a < b → (m.toMultiset.sort (· ≤ ·)).get a ≤ (m.toMultiset.sort (· ≤ ·)).get b := by
    intro a b hab
    have hpw : (m.toMultiset.sort (fun x y => x ≤ y)).Pairwise (fun x y => x ≤ y) :=
      Multiset.pairwise_sort m.toMultiset (fun x y => x ≤ y)
    exact List.pairwise_iff_get.mp hpw a b hab
  exact bulkKoszulSign_of_monotone theta _ hmono

/-- Koszul sign of a concatenation of two words: the product of the two signs times
`(-1)` to the cross count. -/
theorem bulkKoszulSign_append_get {J : Type*} [LinearOrder J] (theta : J → ℤ) (l₁ l₂ : List J) :
    bulkKoszulSign theta (l₁ ++ l₂).get =
      bulkKoszulSign theta l₁.get * bulkKoszulSign theta l₂.get *
        (-1) ^ monomialCrossCount theta l₁ l₂ := by
  have hsucc : ∀ (x : J) (L : List J), bulkKoszulSign theta (x :: L).get =
      (-1) ^ (L.countP fun y => decide (Odd (theta x) ∧ Odd (theta y) ∧ y < x)) *
        bulkKoszulSign theta L.get := by
    intro x L
    rw [bulkKoszulSign_succ]
    have h1 : (fun i => (x :: L).get i.succ) = L.get := funext fun i => by simp
    have h0 : (x :: L).get 0 = x := by simp
    rw [h1, h0]
    simp [List.ofFn_get]
  induction l₁ with
  | nil =>
    simp only [List.nil_append, monomialCrossCount_def, List.map_nil, List.sum_nil, pow_zero, mul_one]
    have hnil : bulkKoszulSign theta (([] : List J).get) = 1 :=
      bulkKoszulSign_empty theta _
    rw [hnil, one_mul]
  | cons x l₁ ih =>
    have hcross : monomialCrossCount theta (x :: l₁) l₂ =
        (l₂.countP fun y => decide (Odd (theta x) ∧ Odd (theta y) ∧ y < x)) +
          monomialCrossCount theta l₁ l₂ := by
      rw [monomialCrossCount_def, monomialCrossCount_def, List.map_cons, List.sum_cons]
    rw [List.cons_append, hsucc x (l₁ ++ l₂), hsucc x l₁, ih, List.countP_append, hcross,
      pow_add, pow_add]
    ring

/-- The cross count of two sorted words is the cross exponent of the monomials. -/
theorem bulkCrossList_sort_eq {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₂ : J →₀ ℕ) :
    monomialCrossCount theta (m₁.toMultiset.sort (· ≤ ·)) (m₂.toMultiset.sort (· ≤ ·)) =
      bulkCrossExp theta m₁ m₂ := by
  have hcountP : ∀ (p : J → Bool) (l : List J),
      l.countP p = (l.map fun q => if p q then 1 else 0).sum := by
    intro p l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.countP_cons, ih, add_comm]
  have hkey : ∀ (m : J →₀ ℕ) (g : J → ℕ),
      (m.toMultiset.map g).sum = m.sum fun j n => n * g j := by
    intro m g
    induction m using Finsupp.induction with
    | zero => simp
    | single_add a n f hn _ ih =>
      rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih,
        Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      have hns : ∀ k : ℕ, ((k • ({a} : Multiset J)).map g).sum = k * g a := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          simp only [succ_nsmul, Multiset.map_add, Multiset.sum_add, ihk,
            Multiset.map_singleton, Multiset.sum_singleton]
          ring
      simp [Finsupp.toMultiset_single, hns]
  have hlist : ∀ (m : J →₀ ℕ) (g : J → ℕ),
      ((m.toMultiset.sort (· ≤ ·)).map g).sum = m.sum fun j n => n * g j := by
    intro m g
    have h1 : ((m.toMultiset.sort (· ≤ ·)).map g).sum =
        (m.toMultiset.map g).sum := by
      rw [← Multiset.sort_eq m.toMultiset (· ≤ ·), Multiset.map_coe]
      simp
    rw [h1, hkey]
  have hinner : ∀ p : J,
      (m₂.toMultiset.sort (· ≤ ·)).countP
          (fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)) =
        m₂.sum fun k nk => if Odd (theta p) ∧ Odd (theta k) ∧ k < p then nk else 0 := by
    intro p
    rw [hcountP, hlist]
    refine Finsupp.sum_congr fun k _ => ?_
    by_cases hcond : Odd (theta p) ∧ Odd (theta k) ∧ k < p <;> simp [hcond]
  rw [monomialCrossCount_def]
  show ((m₁.toMultiset.sort (· ≤ ·)).map
    fun p => (m₂.toMultiset.sort (· ≤ ·)).countP
      fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)).sum = _
  rw [show (fun p => (m₂.toMultiset.sort (· ≤ ·)).countP
      fun q => decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)) =
      fun p => m₂.sum fun k nk => if Odd (theta p) ∧ Odd (theta k) ∧ k < p then nk else 0 from
      funext hinner, hlist]
  rfl

/-- The Koszul sign of two sorted bulk words in concatenation is `(-1)` to the cross
exponent of the two monomials. -/
theorem bulkKoszulSign_sort_append {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₂ : J →₀ ℕ) :
    bulkKoszulSign theta ((m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get) =
      (-1) ^ bulkCrossExp theta m₁ m₂ := by
  have hcross := bulkCrossList_sort_eq theta m₁ m₂
  rw [bulkKoszulSign_append_get, bulkKoszulSign_sort_get theta m₁,
    bulkKoszulSign_sort_get theta m₂, hcross]
  simp

/-- `bulkBeforeExp theta a m`: the sum of the exponents of `m` at odd labels `i < a`. -/
noncomputable def bulkBeforeExp {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m : J →₀ ℕ) : ℕ :=
  m.sum fun i n => if i < a ∧ Odd (theta i) then n else 0

/-- `bulkAfterExp theta a m`: the sum of the exponents of `m` at odd labels `i > a`. -/
noncomputable def bulkAfterExp {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m : J →₀ ℕ) : ℕ :=
  m.sum fun i n => if Odd (theta i) ∧ a < i then n else 0

/-- `bulkOddExp theta m`: the sum of the exponents of `m` at odd labels. -/
noncomputable def bulkOddExp {J : Type*} (theta : J → ℤ) (m : J →₀ ℕ) : ℕ :=
  m.sum fun i n => if Odd (theta i) then n else 0

/-- Cross exponent against a single monomial on the left. -/
theorem bulkCrossExp_single_left {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m₂ : J →₀ ℕ) :
    bulkCrossExp theta (Finsupp.single a 1) m₂ =
      if Odd (theta a) then bulkBeforeExp theta a m₂ else 0 := by
  unfold bulkCrossExp bulkBeforeExp
  simp only [Finsupp.sum_single_index, zero_mul, one_mul]
  by_cases ha : Odd (theta a)
  · rw [if_pos ha]
    refine Finsupp.sum_congr fun k _ => ?_
    by_cases hk : Odd (theta k) <;> by_cases hka : k < a <;> simp [hk, hka, ha]
  · rw [if_neg ha]
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [ha]

/-- Cross exponent against a single monomial on the right. -/
theorem bulkCrossExp_single_right {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m₁ : J →₀ ℕ) :
    bulkCrossExp theta m₁ (Finsupp.single a 1) =
      if Odd (theta a) then bulkAfterExp theta a m₁ else 0 := by
  unfold bulkCrossExp bulkAfterExp
  by_cases ha : Odd (theta a)
  · rw [if_pos ha]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Finsupp.sum_single_index (by
        by_cases hc : Odd (theta j) ∧ Odd (theta a) ∧ a < j <;> simp [hc])]
    by_cases hj : Odd (theta j) <;> by_cases haj : a < j <;> simp [hj, haj, ha]
  · rw [if_neg ha]
    show (∑ j ∈ m₁.support, m₁ j * ((Finsupp.single a 1).sum fun k nk =>
      if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0)) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.sum_single_index (by
        by_cases hc : Odd (theta j) ∧ Odd (theta a) ∧ a < j <;> simp [hc])]
    by_cases hj : Odd (theta j) <;> by_cases haj : a < j <;> simp [hj, haj, ha]

/-- `bulkBeforeExp` is additive in the monomial. -/
theorem bulkBeforeExp_add {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m₁ m₂ : J →₀ ℕ) :
    bulkBeforeExp theta a (m₁ + m₂) = bulkBeforeExp theta a m₁ + bulkBeforeExp theta a m₂ := by
  unfold bulkBeforeExp
  rw [Finsupp.sum_add_index' (by intro i; by_cases hc : i < a ∧ Odd (theta i) <;> simp [hc])
      (by intro i n₁ n₂; by_cases hc : i < a ∧ Odd (theta i) <;> simp [hc])]

/-- `bulkAfterExp` is additive in the monomial. -/
theorem bulkAfterExp_add {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m₁ m₂ : J →₀ ℕ) :
    bulkAfterExp theta a (m₁ + m₂) = bulkAfterExp theta a m₁ + bulkAfterExp theta a m₂ := by
  unfold bulkAfterExp
  rw [Finsupp.sum_add_index' (by intro i; by_cases hc : Odd (theta i) ∧ a < i <;> simp [hc])
      (by intro i n₁ n₂; by_cases hc : Odd (theta i) ∧ a < i <;> simp [hc])]

/-- The odd exponent sum splits at `a` into before, after, and the exponent at `a`. -/
theorem bulkOddExp_eq {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) (m : J →₀ ℕ) :
    bulkOddExp theta m = bulkBeforeExp theta a m + bulkAfterExp theta a m +
      (if Odd (theta a) then m a else 0) := by
  have hsumadd : ∀ (f g : J → ℕ → ℕ),
      m.sum (fun i n => f i n + g i n) = m.sum f + m.sum g := by
    intro f g
    simp only [Finsupp.sum, Finset.sum_add_distrib]
  have hpoint : ∀ (i : J) (n : ℕ), (if Odd (theta i) then n else 0) =
      (if i < a ∧ Odd (theta i) then n else 0) + (if Odd (theta i) ∧ a < i then n else 0) +
        (if i = a ∧ Odd (theta a) then n else 0) := by
    intro i n
    rcases lt_trichotomy i a with h | h | h
    · simp [h, not_lt.mpr h.le, ne_of_lt h]
    · subst h
      simp
    · simp [h, not_lt.mpr h.le]
      intro hh _
      exact absurd hh.symm (ne_of_lt h)
  have hthird : m.sum (fun i n => if i = a ∧ Odd (theta a) then n else 0) =
      if Odd (theta a) then m a else 0 := by
    by_cases ha : Odd (theta a)
    · rw [if_pos ha]
      simp only [Finsupp.sum, ha, and_true, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_coe]
      by_cases ham : a ∈ m.support
      · simp [ham]
      · simp [ham, Finsupp.notMem_support_iff.mp ham]
    · rw [if_neg ha]
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [ha]
  unfold bulkOddExp bulkBeforeExp bulkAfterExp
  have hLHS : m.sum (fun i n => if Odd (theta i) then n else 0) =
      m.sum (fun i n => (if i < a ∧ Odd (theta i) then n else 0) +
        (if Odd (theta i) ∧ a < i then n else 0) +
        (if i = a ∧ Odd (theta a) then n else 0)) :=
    Finsupp.sum_congr fun i _ => hpoint i (m i)
  rw [hLHS, hsumadd, hsumadd, hthird]

/-- `bulkBeforeExp` at a single monomial is zero. -/
theorem bulkBeforeExp_single {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) :
    bulkBeforeExp theta a (Finsupp.single a 1) = 0 := by
  unfold bulkBeforeExp
  rw [Finsupp.sum_single_index (by by_cases hc : a < a ∧ Odd (theta a) <;> simp [hc])]
  simp

/-- `bulkAfterExp` at a single monomial is zero. -/
theorem bulkAfterExp_single {J : Type*} [LinearOrder J] (theta : J → ℤ) (a : J) :
    bulkAfterExp theta a (Finsupp.single a 1) = 0 := by
  unfold bulkAfterExp
  rw [Finsupp.sum_single_index (by by_cases hc : Odd (theta a) ∧ a < a <;> simp [hc])]
  simp

/-- Parity of the weighted theta sum of a monomial is the parity of its odd exponent
sum. -/
theorem bulkOddExp_parity {J : Type*} (theta : J → ℤ) (m : J →₀ ℕ) :
    Odd (m.sum fun j n => (n : ℤ) * theta j) ↔ Odd (bulkOddExp theta m) := by
  have hIntOdd : ∀ z : ℤ, Odd z ↔ ((z : ZMod 2) = 1) := by
    intro z
    rw [Int.odd_iff]
    show (z % 2 = 1) ↔ ((z : ZMod 2) = ((1 : ℤ) : ZMod 2))
    rw [ZMod.intCast_eq_intCast_iff]
    simp [Int.ModEq]
  have hNatOdd : ∀ n : ℕ, Odd n ↔ ((n : ZMod 2) = 1) := by
    intro n
    rw [Nat.odd_iff]
    show (n % 2 = 1) ↔ ((n : ZMod 2) = ((1 : ℕ) : ZMod 2))
    rw [ZMod.natCast_eq_natCast_iff]
    simp [Nat.ModEq]
  have htwo : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have key : (((m.sum fun j n => (n : ℤ) * theta j : ℤ)) : ZMod 2) =
      ((bulkOddExp theta m : ℕ) : ZMod 2) := by
    unfold bulkOddExp
    simp only [Finsupp.sum, Int.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Odd (theta j)
    · rw [Int.cast_mul, (hIntOdd _).mp hj, Int.cast_natCast, if_pos hj, mul_one]
    · have hθ0 : ((theta j : ℤ) : ZMod 2) = 0 := by
        rcases htwo ((theta j : ℤ) : ZMod 2) with h | h
        · exact h
        · exact absurd ((hIntOdd _).mpr h) hj
      rw [Int.cast_mul, hθ0, if_neg hj]
      simp
  calc Odd (m.sum fun j n => (n : ℤ) * theta j)
      ↔ (((m.sum fun j n => (n : ℤ) * theta j : ℤ)) : ZMod 2) = 1 := hIntOdd _
    _ ↔ ((bulkOddExp theta m : ℕ) : ZMod 2) = 1 := by rw [key]
    _ ↔ Odd (bulkOddExp theta m) := (hNatOdd _).symm

/-- The cross count depends only on the second word up to permutation. -/
theorem bulkCrossList_perm_right {J : Type*} [LinearOrder J] (theta : J → ℤ) (l₁ l₂ l₂' : List J)
    (h : List.Perm l₂ l₂') :
    monomialCrossCount theta l₁ l₂ = monomialCrossCount theta l₁ l₂' := by
  rw [monomialCrossCount_def, monomialCrossCount_def]
  congr 1
  exact List.map_congr_left fun p _ => List.Perm.countP_eq _ h

/-- The cross count of a sorted word against any word with the monomial's multiset is
the cross exponent. -/
theorem bulkCrossList_sort_of_multiset {J : Type*} [LinearOrder J] (theta : J → ℤ)
    (m₁ m₂ : J →₀ ℕ) (l₂ : List J) (h : (l₂ : Multiset J) = m₂.toMultiset) :
    monomialCrossCount theta (m₁.toMultiset.sort (· ≤ ·)) l₂ = bulkCrossExp theta m₁ m₂ := by
  have hperm : List.Perm l₂ (m₂.toMultiset.sort (· ≤ ·)) := by
    have h1 : (l₂ : Multiset J) = ((m₂.toMultiset.sort (· ≤ ·)) : Multiset J) := by
      rw [h, Multiset.sort_eq]
    exact Multiset.coe_eq_coe.mp h1
  rw [bulkCrossList_perm_right theta _ _ _ hperm, bulkCrossList_sort_eq]

/-- The multiset of a concatenation of sorted monomial words is the multiset of the
sum monomial. -/
theorem bulkConcatSort_multiset {J : Type*} [LinearOrder J] (blocks : List (J →₀ ℕ)) :
    ((blocks.flatMap fun m => m.toMultiset.sort (· ≤ ·)) : Multiset J) = (blocks.sum).toMultiset := by
  induction blocks with
  | nil => simp
  | cons m ms ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.sort_eq, ih, List.sum_cons,
      Finsupp.toMultiset_add]

end HodgeAtoms
