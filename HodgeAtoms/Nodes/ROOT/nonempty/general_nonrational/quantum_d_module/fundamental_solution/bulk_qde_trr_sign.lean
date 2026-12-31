module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

theorem bulkQDETRRNegOnePowEqOfModTwo {A : Type*} [CommRing A] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : A) ^ a = (-1 : A) ^ b := by
  have e : ∀ n : ℕ, (-1 : A) ^ n = (-1 : A) ^ (n % 2) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]
    simp
  rw [e a, e b, h]

theorem bulkQDETRRCountPToMultiset {I : Type*} [DecidableEq I] (p : I → Prop)
    [DecidablePred p] (u : I →₀ ℕ) :
    u.toMultiset.countP p = u.sum fun j n => if p j then n else 0 := by
  classical
  have hcountPsum : ∀ (s : Finset I) (g : I → Multiset I),
      (∑ j ∈ s, g j).countP p = ∑ j ∈ s, (g j).countP p := by
    intro s g
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.countP_add, ih]
  conv_lhs => rw [← Finsupp.sum_single u]
  simp only [Finsupp.sum, Finsupp.toMultiset_sum, Finsupp.toMultiset_single]
  rw [hcountPsum]
  apply Finset.sum_congr rfl
  intro j _
  have hrep : Multiset.replicate (u j) j =
      ((List.replicate (u j) j : List I) : Multiset I) :=
    (Multiset.coe_replicate (u j) j).symm
  rw [Multiset.nsmul_singleton, hrep, Multiset.coe_countP, List.countP_replicate]
  by_cases hp : p j <;> simp [hp]

theorem bulkQDETRRSumMapToMultiset {I : Type*} [DecidableEq I] (F : I → ℕ)
    (u : I →₀ ℕ) :
    (u.toMultiset.map F).sum = u.sum fun j n => n * F j := by
  classical
  have hmapsum : ∀ (s : Finset I) (g : I → Multiset I),
      ((∑ j ∈ s, g j).map F).sum = ∑ j ∈ s, ((g j).map F).sum := by
    intro s g
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  conv_lhs => rw [← Finsupp.sum_single u]
  simp only [Finsupp.sum, Finsupp.toMultiset_sum, Finsupp.toMultiset_single]
  rw [hmapsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Multiset.nsmul_singleton, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  simp

theorem bulkQDETRRCoeOfFnSingletonSum {I : Type*} {m : ℕ} (f : Fin m → I) :
    ((List.ofFn f : List I) : Multiset I) = ∑ i : Fin m, {f i} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih]
    simp

theorem bulkQDETRRSortedContent {n : ℕ} {I : Type*} [LinearOrder I] [DecidableEq I]
    (w : Fin n → I) (hw : Monotone w) (S : Finset (Fin n)) :
    ((∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.sort (· ≤ ·)) =
      List.ofFn (w ∘ S.orderEmbOfFin rfl) := by
  classical
  have hms : (∑ p ∈ S, Finsupp.single (w p) 1).toMultiset =
      ((List.ofFn (w ∘ S.orderEmbOfFin rfl) : List I) : Multiset I) := by
    calc (∑ p ∈ S, Finsupp.single (w p) 1).toMultiset
        = ∑ p ∈ S, {w p} := by
          rw [Finsupp.toMultiset_sum]
          simp only [Finsupp.toMultiset_single, one_smul]
      _ = ∑ i : Fin S.card, {w (S.orderEmbOfFin rfl i)} := by
          have h := Finset.sum_image (s := Finset.univ)
            (g := ⇑(S.orderEmbOfFin rfl)) (f := fun p : Fin n => ({w p} : Multiset I))
            (fun x _ y _ h => (S.orderEmbOfFin rfl).injective h)
          rwa [Finset.image_orderEmbOfFin_univ] at h
      _ = ((List.ofFn (w ∘ S.orderEmbOfFin rfl) : List I) : Multiset I) :=
          (bulkQDETRRCoeOfFnSingletonSum (w ∘ S.orderEmbOfFin rfl)).symm
  have hperm : ((∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.sort (· ≤ ·)).Perm
      (List.ofFn (w ∘ S.orderEmbOfFin rfl)) :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]; exact hms)
  have hmonoEmb : Monotone (w ∘ S.orderEmbOfFin rfl) :=
    hw.comp (S.orderEmbOfFin rfl).strictMono.monotone
  have hpair : (List.ofFn (w ∘ S.orderEmbOfFin rfl)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_get]
    intro a b hab
    simp only [List.get_ofFn]
    exact hmonoEmb hab.le
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (Multiset.pairwise_sort _ _) hpair hperm

theorem bulkQDETRRContentCompl {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I]
    (w : Fin n → I) (m : I →₀ ℕ)
    (hm : m = ∑ p : Fin n, Finsupp.single (w p) 1) (S : Finset (Fin n)) :
    m - (∑ p ∈ S, Finsupp.single (w p) 1) =
      ∑ p ∈ Sᶜ, Finsupp.single (w p) 1 := by
  classical
  have hsum : (∑ p ∈ S, Finsupp.single (w p) 1) +
      (∑ p ∈ Sᶜ, Finsupp.single (w p) 1) = m := by
    rw [Finset.sum_add_sum_compl, ← hm]
  have hsum' : (∑ p ∈ Sᶜ, Finsupp.single (w p) 1) +
      (∑ p ∈ S, Finsupp.single (w p) 1) = m := by
    rw [add_comm]
    exact hsum
  exact (eq_tsub_of_add_eq hsum').symm

theorem bulkQDETRRCountPSort {I : Type*} [LinearOrder I] [DecidableEq I]
    (p : I → Bool) (u : I →₀ ℕ) :
    u.toMultiset.countP (fun j => p j = true) =
      (u.toMultiset.sort (· ≤ ·)).countP p := by
  classical
  have hsort : ((u.toMultiset.sort (· ≤ ·) : List I) : Multiset I) =
      u.toMultiset := Multiset.sort_eq _ _
  conv_lhs => rw [← hsort]
  rw [Multiset.coe_countP]
  congr 1

theorem bulkQDETRRListCrossEqCrossSum {I : Type*} [LinearOrder I] [DecidableEq I]
    (theta : I → ℤ) (a b : I →₀ ℕ) :
    ((a.toMultiset.sort (· ≤ ·)).map (fun p =>
        (b.toMultiset.sort (· ≤ ·)).countP (fun q =>
          decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)))).sum =
      a.sum fun j nj => nj * (b.sum fun k nk =>
        if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) := by
  classical
  have hcount : ∀ j : I,
      (b.toMultiset.sort (· ≤ ·)).countP (fun q =>
          decide (Odd (theta j) ∧ Odd (theta q) ∧ q < j)) =
        b.sum fun k nk =>
          if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0 := by
    intro j
    have h1 : (b.toMultiset.sort (· ≤ ·)).countP (fun q =>
          decide (Odd (theta j) ∧ Odd (theta q) ∧ q < j)) =
        b.toMultiset.countP (fun k => Odd (theta j) ∧ Odd (theta k) ∧ k < j) := by
      rw [← Multiset.coe_countP, Multiset.sort_eq]
    rw [h1, bulkQDETRRCountPToMultiset]
  have hmap : (a.toMultiset.sort (· ≤ ·)).map (fun p =>
        (b.toMultiset.sort (· ≤ ·)).countP (fun q =>
          decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p))) =
      (a.toMultiset.sort (· ≤ ·)).map (fun j => b.sum fun k nk =>
        if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) := by
    congr 1
    funext j
    exact hcount j
  rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
  exact bulkQDETRRSumMapToMultiset _ a

theorem bulkQDETRRKoszulSorted {I : Type*} [LinearOrder I] (theta : I → ℤ)
    (l : List I) (hl : l.Pairwise (· ≤ ·)) :
    bulkKoszulSign theta l.get = 1 := by
  rw [bulkKoszulSign.eq_def]
  have hzero : (∑ a : Fin l.length, ∑ b : Fin l.length,
      if a < b ∧ Odd (theta (l.get a)) ∧ Odd (theta (l.get b)) ∧
        l.get b < l.get a then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    apply ite_eq_right
    rintro ⟨hab, -, -, hlt⟩
    exact not_lt_of_ge (List.pairwise_iff_get.mp hl a b hab) hlt
  rw [hzero, pow_zero]

theorem bulkQDETRRKoszulAppendList {I : Type*} [LinearOrder I] (theta : I → ℤ) :
    ∀ (l₁ l₂ : List I), l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
      bulkKoszulSign theta (l₁ ++ l₂).get =
        (-1 : ℤ) ^ ((l₁.map (fun p => l₂.countP (fun q =>
          decide (Odd (theta p) ∧ Odd (theta q) ∧ q < p)))).sum) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂
    simp only [List.nil_append, List.map_nil, List.sum_nil, pow_zero]
    exact bulkQDETRRKoszulSorted theta l₂ hl₂
  | cons a l₁ ih =>
    intro l₂ hcons hl₂
    have hpair1 : l₁.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hcons).2
    have hhead : ∀ y ∈ l₁, a ≤ y := (List.pairwise_cons.mp hcons).1
    have hsign := bulkKoszulSign_succ theta (a :: (l₁ ++ l₂)).get
    have h0 : (a :: (l₁ ++ l₂)).get 0 = a := by simp [List.get_eq_getElem]
    have htail : (fun i : Fin (l₁ ++ l₂).length => (a :: (l₁ ++ l₂)).get i.succ) =
        (l₁ ++ l₂).get := by
      funext i
      simp [List.get_eq_getElem]
    show bulkKoszulSign theta (a :: (l₁ ++ l₂)).get = _
    rw [hsign, h0, htail, ih l₂ hpair1 hl₂, ← pow_add]
    congr 1
    have hz : l₁.countP (fun y =>
        decide (Odd (theta a) ∧ Odd (theta y) ∧ y < a)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy hdec
      obtain ⟨-, -, hlt⟩ := of_decide_eq_true hdec
      exact not_lt_of_ge (hhead y hy) hlt
    rw [List.ofFn_get, List.countP_append, hz, List.map_cons, List.sum_cons, zero_add]

theorem bulkQDETRRListCountPCast {I : Type*} (p : I → Bool) (l : List I) :
    ((l.countP p : ℕ) : ZMod 2) =
      (l.map fun j => if p j then (1 : ZMod 2) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true <;> simp [h, ih]
    ring

theorem bulkQDETRRListSumCast (l : List ℕ) :
    ((l.sum : ℕ) : ZMod 2) = (l.map fun n => (n : ZMod 2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Cross term: the Koszul sign of the concatenation of two sorted bulk words is
`(-1)` to the cross exponent counting odd label pairs `k < j` with `j` in the first
monomial and `k` in the second. -/
theorem bulkQDETRRCrossSign {I : Type*} [LinearOrder I] [DecidableEq I]
    (theta : I → ℤ) (a b : I →₀ ℕ) :
    bulkKoszulSign theta
        ((a.toMultiset.sort (· ≤ ·) ++ b.toMultiset.sort (· ≤ ·)).get) =
      (-1 : ℤ) ^ (a.sum fun j nj => nj * (b.sum fun k nk =>
        if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0)) := by
  rw [bulkQDETRRKoszulAppendList theta _ _ (Multiset.pairwise_sort _ _)
    (Multiset.pairwise_sort _ _), bulkQDETRRListCrossEqCrossSum]

/-- The odd count of a finsupp monomial, cast to `ZMod 2`, is the sum over labels
of the multiplicity times the odd indicator. -/
theorem bulkQDETRRCountPCastZMod2 {I : Type*} [DecidableEq I] [Fintype I]
    (odd : I → Bool) (u : I →₀ ℕ) :
    ((u.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) =
      ∑ j : I, (u j : ZMod 2) * (if odd j = true then 1 else 0) := by
  classical
  rw [bulkQDETRRCountPToMultiset,
    Finsupp.sum_fintype _ _ (fun j => by by_cases h : odd j = true <;> simp [h]),
    Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : odd j = true <;> simp [h]

/-- A cross exponent between two finsupp monomials, cast to `ZMod 2`, is the double
sum over label pairs of the multiplicities times the odd-inversion indicator. -/
theorem bulkQDETRRCrossCastZMod2 {I : Type*} [LinearOrder I] [DecidableEq I] [Fintype I]
    (odd : I → Bool) (u v : I →₀ ℕ) :
    ((u.sum fun j nj => nj * (v.sum fun k nk =>
        if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) =
      ∑ j : I, ∑ k : I, (u j : ZMod 2) * (v k : ZMod 2) *
        (if odd j = true ∧ odd k = true ∧ k < j then 1 else 0) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun j => by simp), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.sum_fintype _ _
      (fun k => by by_cases h : odd j = true ∧ odd k = true ∧ k < j <;> simp [h]),
    Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : odd j = true ∧ odd k = true ∧ k < j <;> simp [h, mul_assoc]

/-- Summing a function against the content monomial of a finset of positions in
`ZMod 2` is summing the function over the positions. -/
theorem bulkQDETRRContentSumCast {n : ℕ} {I : Type*} [DecidableEq I]
    (w : Fin n → I) (T : Finset (Fin n)) (F : I → ZMod 2) :
    (((∑ p ∈ T, Finsupp.single (w p) 1) : I →₀ ℕ).sum fun j nj => (nj : ZMod 2) * F j) =
      ∑ p ∈ T, F (w p) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.sum_insert hp,
      Finsupp.sum_add_index (fun j _ => by simp)
        (fun j _ a b => by push_cast; ring),
      ih, Finset.sum_insert hp,
      Finsupp.sum_single_index (a := w p) (b := 1) (by simp)]
    simp

/-- Parity of the two cross exponents: modulo 2, the sum of the cross exponent of
`(a, b)` and of `(b, a)` is the product of the odd counts of `a` and `b`, when no
odd label occurs in both `a` and `b` (the squarefree hypothesis). -/
theorem bulkQDETRRCrossParity {I : Type*} [LinearOrder I] [DecidableEq I] [Fintype I]
    (odd : I → Bool) (a b : I →₀ ℕ)
    (hsq : ∀ j, odd j = true → a j + b j ≤ 1) :
    (((a.sum fun j nj => nj * (b.sum fun k nk =>
          if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) +
        (b.sum fun j nj => nj * (a.sum fun k nk =>
          if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) : ℕ) : ZMod 2) =
      ((a.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) *
        ((b.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) := by
  classical
  rw [Nat.cast_add, bulkQDETRRCrossCastZMod2, bulkQDETRRCrossCastZMod2,
    bulkQDETRRCountPCastZMod2, bulkQDETRRCountPCastZMod2, Finset.sum_mul_sum]
  have hswap : (∑ j : I, ∑ k : I, (b j : ZMod 2) * (a k : ZMod 2) *
        (if odd j = true ∧ odd k = true ∧ k < j then 1 else 0)) =
      ∑ j : I, ∑ k : I, (a j : ZMod 2) * (b k : ZMod 2) *
        (if odd j = true ∧ odd k = true ∧ j < k then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : odd x = true <;> by_cases hy : odd y = true <;>
      by_cases hlt : x < y <;> simp [hx, hy, hlt] <;> ring
  rw [hswap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hj : odd j = true <;> by_cases hk : odd k = true
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [hj, hk, hlt, not_lt.mpr hlt.le]
    · have hprod : a j = 0 ∨ b j = 0 := by
        have h1 := hsq j hj
        omega
      rcases hprod with h | h <;> simp [hj, hk, h]
    · simp [hj, hk, hgt, not_lt.mpr hgt.le]
  · simp [hj, hk]
  · simp [hj, hk]
  · simp [hj, hk]

/-- Parity of the degree exponent in the TRR subset sum: modulo 2 it is the odd
count of the chosen subword times the parities of `i` and `t`, plus the cross
exponent of the chosen subword against its complement. -/
theorem bulkQDETRRDexpParity {n : ℕ} {I : Type*} [LinearOrder I] [DecidableEq I]
    [Fintype I] (w : Fin n → I) (hw : Monotone w) (deg : I → ℕ) (odd : I → Bool)
    (m : I →₀ ℕ) (hm : m = ∑ p : Fin n, Finsupp.single (w p) 1)
    (hoddeq : ∀ j, Odd (deg j) ↔ odd j = true)
    (hsq : ∀ j, odd j = true → m j ≤ 1) (S : Finset (Fin n)) (i t : I) :
    ((∑ p ∈ S, deg (w p) * (deg i + deg t +
        ∑ q ∈ Sᶜ.filter (· < p), deg (w q)) : ℕ) : ZMod 2) =
      ((∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
          (fun j => odd j = true) : ℕ) *
        (((if odd i = true then 1 else 0 : ℕ) : ZMod 2) +
          ((if odd t = true then 1 else 0 : ℕ) : ZMod 2)) +
        (((∑ p ∈ S, Finsupp.single (w p) 1).sum fun j nj => nj *
          ((m - ∑ p ∈ S, Finsupp.single (w p) 1).sum fun k nk =>
            if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) := by
  classical
  set a : I →₀ ℕ := ∑ p ∈ S, Finsupp.single (w p) 1 with hadef
  set b : I →₀ ℕ := m - a with hbdef
  have hcompl : b = ∑ p ∈ Sᶜ, Finsupp.single (w p) 1 :=
    bulkQDETRRContentCompl w m hm S
  have hdegcast : ∀ j : I, ((deg j : ℕ) : ZMod 2) =
      (if odd j = true then 1 else 0) := by
    intro j
    have h2 : (2 : ZMod 2) = 0 := by decide
    by_cases h : odd j = true
    · obtain ⟨k, hk⟩ := (hoddeq j).mpr h
      rw [hk]; push_cast; simp [h, h2]
    · have hev : Even (deg j) :=
        Nat.not_odd_iff_even.mp (fun ho => h ((hoddeq j).mp ho))
      obtain ⟨k, hk⟩ := hev
      have hk2 : deg j = 2 * k := by rw [hk]; ring
      rw [hk2]; push_cast; simp [h, h2]
  have hcountS : ((a.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) =
      ∑ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0) := by
    calc ((a.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2)
        = a.sum (fun j nj => (nj : ZMod 2) *
            (if odd j = true then (1 : ZMod 2) else 0)) := by
          rw [bulkQDETRRCountPCastZMod2,
            Finsupp.sum_fintype _ _ (fun j => by simp)]
      _ = ∑ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0) :=
          bulkQDETRRContentSumCast w S
            (fun j => if odd j = true then (1 : ZMod 2) else 0)
  have huniq : ∀ p q : Fin n, p ≠ q → odd (w p) = true → odd (w q) = true →
      w p ≠ w q := by
    intro p q hpq hp hq hEq
    have hm_apply : m (w p) =
        (Finset.univ.filter (fun r => w r = w p)).card := by
      rw [hm, Finsupp.finsetSum_apply, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finsupp.single_apply]
    have hsub : ({p, q} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun r => w r = w p) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr ⊢
      rcases hr with rfl | rfl
      · rfl
      · exact hEq.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hpq] at hcard
    have hle1 := hsq (w p) hp
    omega
  have hterm : ∀ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0) *
        (∑ q ∈ Sᶜ.filter (· < p), (if odd (w q) = true then 1 else 0)) =
      ∑ q ∈ Sᶜ, (if odd (w p) = true then (1 : ZMod 2) else 0) *
        (if odd (w q) = true then 1 else 0) * (if w q < w p then 1 else 0) := by
    intro p hpS
    by_cases hpodd : odd (w p) = true
    · rw [if_pos hpodd, one_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hqodd : odd (w q) = true
      · have hqp : q ≠ p := by
          intro hEq
          subst hEq
          exact (Finset.mem_compl.mp hq) hpS
        have hiff : (q < p) ↔ (w q < w p) := by
          constructor
          · intro hlt
            exact lt_of_le_of_ne (hw hlt.le)
              (huniq q p hqp hqodd hpodd)
          · intro hlt
            by_contra hnot
            push_neg at hnot
            exact not_lt.mpr (hw hnot) hlt
        by_cases hlt : q < p
        · rw [if_pos hlt, if_pos (hiff.mp hlt)]; simp [hqodd]
        · rw [if_neg hlt, if_neg (fun hv => hlt (hiff.mpr hv))]; simp [hqodd]
      · simp [hqodd]
    · simp [hpodd]
  have hcross : (∑ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0) *
        (∑ q ∈ Sᶜ.filter (· < p), (if odd (w q) = true then 1 else 0))) =
      ((a.sum fun j nj => nj * (b.sum fun k nk =>
        if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) := by
    calc (∑ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0) *
          (∑ q ∈ Sᶜ.filter (· < p), (if odd (w q) = true then 1 else 0)))
        = ∑ p ∈ S, ∑ q ∈ Sᶜ, (if odd (w p) = true then (1 : ZMod 2) else 0) *
            (if odd (w q) = true then 1 else 0) * (if w q < w p then 1 else 0) :=
          Finset.sum_congr rfl hterm
      _ = a.sum (fun j nj => (nj : ZMod 2) * (b.sum fun k nk => (nk : ZMod 2) *
            ((if odd j = true then (1 : ZMod 2) else 0) *
              (if odd k = true then 1 else 0) * (if k < j then 1 else 0)))) := by
          rw [hadef, bulkQDETRRContentSumCast w S
            (fun j => b.sum fun k nk => (nk : ZMod 2) *
              ((if odd j = true then (1 : ZMod 2) else 0) *
                (if odd k = true then 1 else 0) * (if k < j then 1 else 0)))]
          apply Finset.sum_congr rfl
          intro p _
          rw [hcompl, bulkQDETRRContentSumCast w Sᶜ
            (fun k => (if odd (w p) = true then (1 : ZMod 2) else 0) *
              (if odd k = true then 1 else 0) * (if k < w p then 1 else 0))]
      _ = ((a.sum fun j nj => nj * (b.sum fun k nk =>
            if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) := by
          have e1 : a.sum (fun j nj => (nj : ZMod 2) * (b.sum fun k nk =>
                (nk : ZMod 2) * ((if odd j = true then (1 : ZMod 2) else 0) *
                  (if odd k = true then 1 else 0) * (if k < j then 1 else 0)))) =
              ∑ j : I, ∑ k : I, (a j : ZMod 2) * (b k : ZMod 2) *
                (if odd j = true ∧ odd k = true ∧ k < j then 1 else 0) := by
            rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finsupp.sum_fintype _ _ (fun k => by simp), Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            by_cases hj : odd j = true <;> by_cases hk : odd k = true <;>
              by_cases hlt : k < j <;> simp [hj, hk, hlt, mul_assoc]
          rw [e1, bulkQDETRRCrossCastZMod2]
  have hLHS : ((∑ p ∈ S, deg (w p) * (deg i + deg t +
        ∑ q ∈ Sᶜ.filter (· < p), deg (w q)) : ℕ) : ZMod 2) =
      (∑ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0)) *
        ((if odd i = true then 1 else 0) + (if odd t = true then 1 else 0)) +
      ∑ p ∈ S, (if odd (w p) = true then (1 : ZMod 2) else 0) *
        (∑ q ∈ Sᶜ.filter (· < p), (if odd (w q) = true then 1 else 0)) := by
    rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have hinner : (∑ q ∈ Sᶜ.filter (· < p), ((deg (w q) : ℕ) : ZMod 2)) =
        ∑ q ∈ Sᶜ.filter (· < p), (if odd (w q) = true then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl (fun q _ => hdegcast (w q))
    rw [Nat.cast_mul, hdegcast (w p), Nat.cast_add, Nat.cast_add, hdegcast i,
      hdegcast t, Nat.cast_sum, hinner, mul_add]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hLHS, ← hcountS, ← hcross]

/-- The sign identity in the TRR step: the product of signs from the TRR subset
formula, the bubble move and the reorder, applied to the split subwords of a
sorted word `w` at `S` and its complement, equals the Koszul sign of the split
sorted word times the remaining sign exponents, with the sorted subwords
replacing the `orderEmbOfFin` subwords in the correlator insertions. -/
theorem bulkQDETRRSignId {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H]
    [Module A H] [AddCommMonoid D] [LinearOrder I] [Fintype I] [DecidableEq I]
    (Btab : Module.Basis I A H) (dualIns : I → H) (deg : I → ℕ) (odd : I → Bool)
    (cor : D → ℕ → List H → Module.Dual A H) (i t : I) (m : I →₀ ℕ) (k : ℕ) (z : H)
    {n : ℕ} (w : Fin n → I) (hm : m = ∑ p : Fin n, Finsupp.single (w p) 1)
    (hmono : Monotone w) (hoddeq : ∀ j, Odd (deg j) ↔ odd j = true)
    (hsq : ∀ j, odd j = true → m j ≤ 1) :
    ∀ (dg : D × D) (S : Finset (Fin n)) (e : I),
      ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
        ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
            (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
        ((((-1 : A) ^ ((∑ p ∈ S, deg (w p) * (deg i + deg t +
              ∑ q ∈ Sᶜ.filter (· < p), deg (w q))) +
            (if odd i = true ∧ odd t = true then 1 else 0) +
            (if odd t = true then
              (List.ofFn (w ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
            (if odd e = true then 1 + (if odd i = true then 1 else 0) +
              (if odd t = true then 1 else 0) +
              (List.ofFn (w ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0))) *
          ((-1 : A) ^ (if odd e = true then
              (List.ofFn (w ∘ (S.orderEmbOfFin rfl))).countP odd else 0)) *
          ((-1 : A) ^ ((if odd e = true ∧ odd i = true then 1 else 0) +
              (if odd e = true then
                (List.ofFn (w ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0) +
              (if odd e = true ∧ odd t = true then 1 else 0) +
              (if odd t = true then
                (List.ofFn (w ∘ (Sᶜ.orderEmbOfFin rfl))).countP odd else 0)))) *
        (cor dg.2 k (Btab e ::
            (List.ofFn (w ∘ (S.orderEmbOfFin rfl))).map (⇑Btab)) z *
          cor dg.1 0 (Btab i :: Btab t ::
            (List.ofFn (w ∘ (Sᶜ.orderEmbOfFin rfl))).map (⇑Btab)) (dualIns e))) =
      ((algebraMap ℚ A) ((m.prod fun _ n => (n.factorial : ℚ)))⁻¹ *
        ((-1 : A) ^ (m.toMultiset.countP (fun j => odd j = true) *
            (m.toMultiset.countP (fun j => odd j = true) - 1) / 2))) *
        ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
            ((((m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.sort (· ≤ ·)) ++
              ((∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.sort (· ≤ ·))).get) : A) *
          (((-1 : A) ^ ((if odd i = true then
                (∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true) else 0) +
              (if odd t = true then
                (∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true) else 0) +
              ((m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true) *
                (∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true)) +
              (if odd i = true ∧ odd t = true then 1 else 0) +
              (if odd t = true then
                (m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true) else 0) +
              (if odd e = true then 1 + (if odd i = true then 1 else 0) +
                (if odd t = true then 1 else 0) +
                (m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true) else 0) +
              (if odd e = true then
                (∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                  (fun j => odd j = true) else 0) +
              ((if odd e = true ∧ odd i = true then 1 else 0) +
                (if odd e = true then
                  (m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                    (fun j => odd j = true) else 0) +
                (if odd e = true ∧ odd t = true then 1 else 0) +
                (if odd t = true then
                  (m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.countP
                    (fun j => odd j = true) else 0)))) *
          (cor dg.2 k (Btab e ::
              ((∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.sort (· ≤ ·)).map
                (⇑Btab)) z *
            cor dg.1 0 (Btab i :: Btab t ::
              ((m - ∑ p ∈ S, Finsupp.single (w p) 1).toMultiset.sort (· ≤ ·)).map
                (⇑Btab)) (dualIns e)))) := by
  classical
  intro dg S e
  set a : I →₀ ℕ := ∑ p ∈ S, Finsupp.single (w p) 1 with hadef
  set b : I →₀ ℕ := m - a with hbdef
  have hcompl : b = ∑ p ∈ Sᶜ, Finsupp.single (w p) 1 :=
    bulkQDETRRContentCompl w m hm S
  have hpostS : List.ofFn (w ∘ (S.orderEmbOfFin rfl)) =
      a.toMultiset.sort (· ≤ ·) :=
    (bulkQDETRRSortedContent w hmono S).symm
  have hpostSc : List.ofFn (w ∘ (Sᶜ.orderEmbOfFin rfl)) =
      b.toMultiset.sort (· ≤ ·) := by
    rw [hcompl]
    exact (bulkQDETRRSortedContent w hmono Sᶜ).symm
  have hhab : a + b = m := by
    rw [hcompl, hadef, hm, Finset.sum_add_sum_compl]
  have hsqab : ∀ j : I, odd j = true → a j + b j ≤ 1 := by
    intro j hj
    have h2 : (a + b) j = m j := by rw [hhab]
    rw [Finsupp.add_apply] at h2
    have hle1 := hsq j hj
    omega
  have htheta : ∀ j : I, Odd ((fun j => if odd j = true then (1 : ℤ) else 0) j) ↔
      odd j = true := by
    intro j
    by_cases h : odd j = true <;> simp [h]
  have hkos : ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
        ((b.toMultiset.sort (· ≤ ·) ++ a.toMultiset.sort (· ≤ ·)).get) : ℤ) : A) =
      (-1 : A) ^ (b.sum fun j nj => nj * (a.sum fun k nk =>
        if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) := by
    rw [bulkQDETRRCrossSign]
    push_cast
    congr 1
    apply Finsupp.sum_congr
    intro j _
    congr 1
    apply Finsupp.sum_congr
    intro k _
    have hj' := htheta j
    have hk' := htheta k
    by_cases hj : odd j = true <;> by_cases hk : odd k = true <;>
      by_cases hlt : k < j <;> simp [hj, hk, hlt, hj', hk']
  have hdexp : ((∑ p ∈ S, deg (w p) * (deg i + deg t +
        ∑ q ∈ Sᶜ.filter (· < p), deg (w q)) : ℕ) : ZMod 2) =
      ((a.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) *
        (((if odd i = true then 1 else 0 : ℕ) : ZMod 2) +
          ((if odd t = true then 1 else 0 : ℕ) : ZMod 2)) +
        ((a.sum fun j nj => nj * (b.sum fun k nk =>
          if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) :=
    bulkQDETRRDexpParity w hmono deg odd m hm hoddeq hsq S i t
  have hcrossPar : (((a.sum fun j nj => nj * (b.sum fun k nk =>
          if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) +
        (b.sum fun j nj => nj * (a.sum fun k nk =>
          if odd j = true ∧ odd k = true ∧ k < j then nk else 0)) : ℕ) : ZMod 2) =
      ((a.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) *
        ((b.toMultiset.countP (fun j => odd j = true) : ℕ) : ZMod 2) :=
    bulkQDETRRCrossParity odd a b hsqab
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hdexp
  simp only [Nat.cast_add] at hcrossPar
  rw [hpostS, hpostSc]
  simp only [← bulkQDETRRCountPSort]
  set E1 : ℕ := (∑ p ∈ S, deg (w p) * (deg i + deg t +
      ∑ q ∈ Sᶜ.filter (· < p), deg (w q))) +
    (if odd i = true ∧ odd t = true then 1 else 0) +
    (if odd t = true then b.toMultiset.countP (fun j => odd j = true) else 0) +
    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
      (if odd t = true then 1 else 0) +
      b.toMultiset.countP (fun j => odd j = true) else 0) with hE1def
  set E2 : ℕ := (if odd e = true then
    a.toMultiset.countP (fun j => odd j = true) else 0) with hE2def
  set E3 : ℕ := (if odd e = true ∧ odd i = true then 1 else 0) +
    (if odd e = true then b.toMultiset.countP (fun j => odd j = true) else 0) +
    (if odd e = true ∧ odd t = true then 1 else 0) +
    (if odd t = true then b.toMultiset.countP (fun j => odd j = true) else 0) with hE3def
  set ER : ℕ := (if odd i = true then
      a.toMultiset.countP (fun j => odd j = true) else 0) +
    (if odd t = true then a.toMultiset.countP (fun j => odd j = true) else 0) +
    (b.toMultiset.countP (fun j => odd j = true) *
      a.toMultiset.countP (fun j => odd j = true)) +
    (if odd i = true ∧ odd t = true then 1 else 0) +
    (if odd t = true then b.toMultiset.countP (fun j => odd j = true) else 0) +
    (if odd e = true then 1 + (if odd i = true then 1 else 0) +
      (if odd t = true then 1 else 0) +
      b.toMultiset.countP (fun j => odd j = true) else 0) +
    (if odd e = true then a.toMultiset.countP (fun j => odd j = true) else 0) +
    ((if odd e = true ∧ odd i = true then 1 else 0) +
      (if odd e = true then b.toMultiset.countP (fun j => odd j = true) else 0) +
      (if odd e = true ∧ odd t = true then 1 else 0) +
      (if odd t = true then b.toMultiset.countP (fun j => odd j = true) else 0)) with hERdef
  set X : ℕ := b.sum fun j nj => nj * (a.sum fun k nk =>
    if odd j = true ∧ odd k = true ∧ k < j then nk else 0) with hXdef
  simp only [hXdef] at hcrossPar
  have hmodeq : (E1 + E2 + E3) % 2 = (X + ER) % 2 := by
    have hcast : ((E1 + E2 + E3 : ℕ) : ZMod 2) = ((X + ER : ℕ) : ZMod 2) := by
      simp only [hE1def, hE2def, hE3def, hERdef, hXdef, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hdexp]
      simp only [mul_add, mul_ite, mul_one, mul_zero]
      rw [show ((b.toMultiset.countP (fun j => odd j = true) : ZMod 2) *
            (a.toMultiset.countP (fun j => odd j = true) : ZMod 2)) =
          ((a.sum fun j nj => nj * (b.sum fun k nk =>
              if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) +
            ((b.sum fun j nj => nj * (a.sum fun k nk =>
              if odd j = true ∧ odd k = true ∧ k < j then nk else 0) : ℕ) : ZMod 2) from by
        rw [mul_comm]; exact hcrossPar.symm]
      ring_nf
      simp only [show ∀ x : ZMod 2, x * 2 = 0 from fun x => by
        rw [show (2 : ZMod 2) = 0 by decide, mul_zero], add_zero]
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp hcast
  rw [← pow_add, ← pow_add]
  have hpow : (-1 : A) ^ (E1 + E2 + E3) = (-1 : A) ^ (X + ER) :=
    bulkQDETRRNegOnePowEqOfModTwo hmodeq
  rw [hpow]
  conv_lhs => rw [pow_add]
  have hkos' : ((bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
        ((b.toMultiset.sort (· ≤ ·) ++ a.toMultiset.sort (· ≤ ·)).get) : ℤ) : A) =
      (-1 : A) ^ X := by
    rw [hXdef]
    exact hkos
  rw [← hkos']
  ring

end HodgeAtoms
