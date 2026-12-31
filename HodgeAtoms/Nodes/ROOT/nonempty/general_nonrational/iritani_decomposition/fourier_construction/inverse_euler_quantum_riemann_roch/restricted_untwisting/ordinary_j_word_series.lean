module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_sum
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Algebra.Algebra.Rat
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.insert
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- For a graded-symmetric evaluation on lists, moving a letter past a list multiplies the
evaluation by `(-1)` to the number of odd letters passed when the moved letter is odd. -/
private theorem list_cons_eq_append_singleton {I R : Type*} [AddCommGroup R] [Module ℚ R]
    (odd : I → Bool) (C : List I → R)
    (hsym : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      C (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l₁ ++ y :: x :: l₂))
    (i : I) : ∀ (p w : List I),
    C (p ++ i :: w) =
      ((-1 : ℚ) ^ (if odd i = true then w.countP (fun j => odd j = true) else 0)) •
        C (p ++ w ++ [i])
  | p, [] => by simp
  | p, y :: t => by
    rw [hsym p i y t]
    have h1 : p ++ y :: i :: t = (p ++ [y]) ++ i :: t := by simp
    have h2 : (p ++ [y]) ++ t ++ [i] = p ++ (y :: t) ++ [i] := by simp
    rw [h1, list_cons_eq_append_singleton odd C hsym i (p ++ [y]) t, h2, smul_smul, ← pow_add]
    congr 2
    by_cases hi : odd i = true <;> by_cases hy : odd y = true <;>
      simp [hi, hy, Nat.add_comm]

/-- Inserting one bulk letter at the end of a graded-symmetric evaluation: the left-derivative
coefficient at `m + e_i` equals the bulk coefficient at `m` of the evaluation with `i` placed
at the end, with no extra sign. -/
theorem fourierLeft_descendantBulkCoefficient_snoc {I R : Type*} [LinearOrder I]
    [AddCommGroup R] [Module ℚ R] (odd : I → Bool) (C : List I → R)
    (hsym : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      C (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l₁ ++ y :: x :: l₂))
    (i : I) (m : I →₀ ℕ) :
    ((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℚ) •
        descendantBulkCoefficient odd (m + Finsupp.single i (1 : ℕ)) C =
      descendantBulkCoefficient odd m (fun w => C (w ++ [i])) := by
  classical
  rw [fourierLeft_insert_descendantBulkCoefficient odd C hsym i m]
  by_cases hrep : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
  · rw [descendantBulkCoefficient_of_repeated odd m _ hrep,
      descendantBulkCoefficient_of_repeated odd m _ hrep, smul_zero]
  · have hsqm : ∀ j ∈ m.support, odd j = true → m j ≤ 1 := by
      intro j hj hodd
      by_contra hlt
      exact hrep ⟨j, hj, hodd, Nat.lt_of_not_le hlt⟩
    have hsym_cons : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
        (fun w => C (i :: w)) (l₁ ++ x :: y :: l₂) =
          ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
            (fun w => C (i :: w)) (l₁ ++ y :: x :: l₂) :=
      fun l₁ x y l₂ => hsym (i :: l₁) x y l₂
    have hsym_snoc : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
        (fun w => C (w ++ [i])) (l₁ ++ x :: y :: l₂) =
          ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
            (fun w => C (w ++ [i])) (l₁ ++ y :: x :: l₂) := fun l₁ x y l₂ => by
      simpa [List.append_assoc] using hsym l₁ x y (l₂ ++ [i])
    rw [descendantBulkCoefficient_eq_sorted odd (fun w => C (i :: w)) hsym_cons m hsqm,
      descendantBulkCoefficient_eq_sorted odd (fun w => C (w ++ [i])) hsym_snoc m hsqm]
    have hmove := list_cons_eq_append_singleton odd C hsym i [] (m.toMultiset.sort (· ≤ ·))
    simp only [List.nil_append] at hmove
    have hcount : (m.toMultiset.sort (· ≤ ·)).countP (fun j => odd j = true) =
        m.toMultiset.countP (fun j => odd j = true) := by
      have hperm : List.Perm (m.toMultiset.sort (· ≤ ·)) m.toMultiset.toList := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
      rw [hperm.countP_eq]
      conv_rhs => rw [← Multiset.coe_toList (s := m.toMultiset)]
      rw [Multiset.coe_countP]
    rw [hcount] at hmove
    rw [hmove]
    set s := if odd i = true then m.toMultiset.countP (fun j => odd j = true) else 0
    have hsq : ((-1 : ℚ) ^ s) * ((-1 : ℚ) ^ s) = 1 := by
      rw [← pow_add, show s + s = 2 * s by ring, pow_mul]
      norm_num
    rw [smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    set oc := m.toMultiset.countP (fun i => odd i = true)
    set p := (m.prod fun _ n => (n.factorial : ℚ))⁻¹
    calc (-1 : ℚ) ^ s * p * (-1 : ℚ) ^ (oc * (oc - 1) / 2) * (-1 : ℚ) ^ s
        = ((-1 : ℚ) ^ s * (-1 : ℚ) ^ s) * (p * (-1 : ℚ) ^ (oc * (oc - 1) / 2)) := by ring
      _ = p * (-1 : ℚ) ^ (oc * (oc - 1) / 2) := by rw [hsq, one_mul]

/-- The product of powers `f j ^ m j` over the sorted support of a finitely supported function `m`
equals the product of `f` over the sorted multiset `m.toMultiset.sort (· ≤ ·)`. -/
theorem monomialListProd_eq_sorted {I S : Type*} [LinearOrder I] [Monoid S]
    (f : I → S) (m : I →₀ ℕ) :
    ((m.support.sort (· ≤ ·)).map fun j => f j ^ m j).prod =
      ((m.toMultiset.sort (· ≤ ·)).map f).prod := by
  have hflat : m.toMultiset.sort (· ≤ ·) =
      (m.support.sort (· ≤ ·)).flatMap (fun j => List.replicate (m j) j) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_flatMap]
      refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      refine (Finset.pairwise_sort m.support (· ≤ ·)).imp_of_mem ?_
      intro a b _ _ hab x hx y hy
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      exact hab
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      change m.toMultiset = ↑((m.support.sort (· ≤ ·)).flatMap fun j => List.replicate (m j) j)
      rw [Finsupp.toMultiset_apply, Finsupp.sum]
      have hms : (↑((m.support.sort (· ≤ ·)).flatMap fun j => List.replicate (m j) j) : Multiset I) =
          (((m.support.sort (· ≤ ·)).map fun j => (↑(List.replicate (m j) j) : Multiset I))).sum := by
        induction (m.support.sort (· ≤ ·)) with
        | nil => simp
        | cons a t ih =>
          rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← Multiset.coe_add, ih]
      rw [hms]
      have hperm := (Finset.sort_perm_toList m.support (· ≤ ·)).map
        (fun j => (↑(List.replicate (m j) j) : Multiset I))
      rw [hperm.sum_eq, Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Multiset.coe_replicate, Multiset.nsmul_singleton]
  rw [hflat, List.map_flatMap]
  have hprod_flatMap : ∀ (l : List I),
      (l.flatMap fun a => List.map f (List.replicate (m a) a)).prod =
        (l.map fun a => f a ^ m a).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ih,
        List.map_replicate, List.prod_replicate]
  exact (hprod_flatMap _).symm

/-- The Koszul sign of an adjacent transposition `k ↔ k + 1` is `-1` when both entries are odd
and `1` otherwise. -/
theorem bulkKoszulSign_swap_adjacent {n : ℕ} (e : Fin n → ℤ) (k : ℕ) (hk : k + 1 < n) :
    bulkKoszulSign e (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      (-1 : ℤ) ^ (if Odd (e ⟨k, by omega⟩) ∧ Odd (e ⟨k + 1, hk⟩) then 1 else 0) := by
  let i₀ : Fin n := ⟨k, by omega⟩
  let i₁ : Fin n := ⟨k + 1, hk⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hlt01 : i₀ < i₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
  rw [bulkKoszulSign_pow_eq]
  congr 1
  have hpair : ∀ (a b : Fin n),
      (a < b ∧ Odd (e (σ a)) ∧ Odd (e (σ b)) ∧ σ b < σ a) ↔
      (a = i₀ ∧ b = i₁ ∧ Odd (e i₀) ∧ Odd (e i₁)) := by
    intro a b
    constructor
    · rintro ⟨hab, ha, hb, hba⟩
      have ha_eq : a = i₀ ∧ b = i₁ := by
        by_cases ha0 : a = i₀
        · subst ha0
          have hσa : σ i₀ = i₁ := Equiv.swap_apply_left _ _
          rw [hσa] at hba
          by_cases hb1 : b = i₁
          · exact ⟨rfl, hb1⟩
          · have hb0 : b ≠ i₀ := ne_of_gt hab
            have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0 hb1
            rw [hσb] at hba
            have : b.val < k + 1 := hba
            have : k < b.val := hab
            omega
        · by_cases ha1 : a = i₁
          · subst ha1
            have hσa : σ i₁ = i₀ := Equiv.swap_apply_right _ _
            have hb0 : b ≠ i₀ := ne_of_gt (hlt01.trans hab)
            have hb1 : b ≠ i₁ := ne_of_gt hab
            have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0 hb1
            rw [hσa, hσb] at hba
            exact absurd (hlt01.trans hab) (not_lt.mpr hba.le)
          · have hσa : σ a = a := Equiv.swap_apply_of_ne_of_ne ha0 ha1
            rw [hσa] at hba
            by_cases hb0 : b = i₀
            · subst hb0
              have hσb : σ i₀ = i₁ := Equiv.swap_apply_left _ _
              rw [hσb] at hba
              exact absurd (hab.trans hlt01) (not_lt.mpr hba.le)
            · by_cases hb1 : b = i₁
              · subst hb1
                have hσb : σ i₁ = i₀ := Equiv.swap_apply_right _ _
                rw [hσb] at hba
                have : a.val < k + 1 := hab
                have : k < a.val := hba
                omega
              · have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0 hb1
                rw [hσb] at hba
                exact absurd hab (not_lt.mpr hba.le)
      rcases ha_eq with ⟨rfl, rfl⟩
      rw [show σ i₀ = i₁ from Equiv.swap_apply_left _ _] at ha
      rw [show σ i₁ = i₀ from Equiv.swap_apply_right _ _] at hb
      exact ⟨rfl, rfl, hb, ha⟩
    · rintro ⟨rfl, rfl, h0, h1⟩
      rw [show σ i₀ = i₁ from Equiv.swap_apply_left _ _,
        show σ i₁ = i₀ from Equiv.swap_apply_right _ _]
      exact ⟨hlt01, h1, h0, hlt01⟩
  have hsum : (∑ a : Fin n, ∑ b : Fin n,
        if a < b ∧ Odd (e (σ a)) ∧ Odd (e (σ b)) ∧ σ b < σ a then 1 else 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        if a = i₀ ∧ b = i₁ ∧ Odd (e i₀) ∧ Odd (e i₁) then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact if_congr (hpair a b) rfl rfl
  rw [hsum, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single i₁]
    · simp [i₀, i₁]
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any function on lists that is graded-symmetric under permutations of `Fin n` satisfies the
adjacent-swap graded symmetry hypothesis of `descendantBulkCoefficient_eq_sorted`. -/
theorem adjacent_swap_of_perm_koszul {I : Type*} (dg : I → ℤ) (C : List I → ℂ)
    (hperm : ∀ (n : ℕ) (w : Fin n → I) (σ : Equiv.Perm (Fin n)),
      C (List.ofFn (w ∘ σ)) = (bulkKoszulSign (dg ∘ w) σ : ℂ) * C (List.ofFn w))
    (l₁ : List I) (x y : I) (l₂ : List I) :
    C (l₁ ++ x :: y :: l₂) =
      ((-1 : ℚ) ^ (if decide (Odd (dg x)) = true ∧ decide (Odd (dg y)) = true then 1 else 0)) •
        C (l₁ ++ y :: x :: l₂) := by
  let L : List I := l₁ ++ y :: x :: l₂
  have hk : l₁.length + 1 < L.length := by
    simp [L]
  let w : Fin L.length → I := L.get
  let i₀ : Fin L.length := ⟨l₁.length, by omega⟩
  let i₁ : Fin L.length := ⟨l₁.length + 1, hk⟩
  let σ : Equiv.Perm (Fin L.length) := Equiv.swap i₀ i₁
  have hwi₀ : w i₀ = y := by
    simp [w, i₀, L]
  have hwi₁ : w i₁ = x := by
    simp [w, i₁, L]
  have hL : List.ofFn w = L := List.ofFn_get L
  have hLswap : List.ofFn (w ∘ σ) = l₁ ++ x :: y :: l₂ := by
    apply List.ext_getElem
    · simp [L]; omega
    · intro n hn1 hn2
      rw [List.getElem_ofFn]
      change w (σ ⟨n, by simpa [L] using hn2⟩) = (l₁ ++ x :: y :: l₂)[n]
      by_cases hlt : n < l₁.length
      · have hne0 : (⟨n, by simpa [L] using hn2⟩ : Fin L.length) ≠ i₀ := by
          intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
        have hne1 : (⟨n, by simpa [L] using hn2⟩ : Fin L.length) ≠ i₁ := by
          intro h; have := congrArg Fin.val h; dsimp [i₁] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp [w, L, List.getElem_append_left hlt]
      · by_cases heq0 : n = l₁.length
        · subst heq0
          have : (⟨l₁.length, by simp [L]⟩ : Fin L.length) = i₀ := rfl
          rw [this, Equiv.swap_apply_left, hwi₁]
          simp
        · by_cases heq1 : n = l₁.length + 1
          · subst heq1
            have : (⟨l₁.length + 1, by simp [L]⟩ : Fin L.length) = i₁ := rfl
            rw [this, Equiv.swap_apply_right, hwi₀]
            simp
          · have hgt : l₁.length + 1 < n := by omega
            have hne0 : (⟨n, by simpa [L] using hn2⟩ : Fin L.length) ≠ i₀ := by
              intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
            have hne1 : (⟨n, by simpa [L] using hn2⟩ : Fin L.length) ≠ i₁ := by
              intro h; have := congrArg Fin.val h; dsimp [i₁] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
            have hge : l₁.length ≤ n := by omega
            have hge2 : 2 ≤ n - l₁.length := by omega
            simp only [w, L, List.get_eq_getElem, List.getElem_append_right hge]
            obtain ⟨r, hr⟩ : ∃ r, n - l₁.length = r + 2 := ⟨n - l₁.length - 2, by omega⟩
            simp [hr]
  rw [← hLswap, hperm L.length w σ, hL]
  have hsign := bulkKoszulSign_swap_adjacent (dg ∘ w) l₁.length hk
  change bulkKoszulSign (dg ∘ w) σ = _ at hsign
  rw [hsign]
  change ((Int.cast ((-1 : ℤ) ^ (if Odd (dg (w i₀)) ∧ Odd (dg (w i₁)) then 1 else 0)) : ℂ)) * C L = _
  rw [hwi₀, hwi₁, Rat.smul_def]
  push_cast
  congr 1
  by_cases hx : Odd (dg x) <;> by_cases hy : Odd (dg y) <;> simp [hx, hy]

/-- In a `ℂ`-algebra with super-parity, the square of any odd element is zero. -/
private theorem odd_sq_eq_zero {S : Type*} [Ring S] [Algebra ℂ S]
    {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) {x : S} (hx : x ∈ P (1 : ℤ)) :
    x * x = 0 := by
  have hc := (superCommute_iff 1 1 x x).mp (hP.comm 1 1 x x hx hx)
  have hodd : Odd (1 : ℤ) := odd_one
  rw [ite_eq_left ⟨hodd, hodd⟩, neg_one_smul] at hc
  have h2 : (2 : ℂ) • (x * x) = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (x * x)]
    congr 1
  calc x * x = (2 : ℂ)⁻¹ • ((2 : ℂ) • (x * x)) := by
        rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- If a word repeats a letter of odd degree, its `wordProd` vanishes. -/
private theorem wordProd_eq_zero_of_repeated_odd {Λ S : Type*} [Ring S] [Algebra ℂ S]
    {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) (dg : Λ → ℤ) (τ : Λ → S)
    (hτ : ∀ l, τ l ∈ P (dg l)) {m : ℕ} (w : Fin m → Λ) {i j : Fin m}
    (hij : i ≠ j) (hw : w i = w j) (hodd : Odd (dg (w i))) :
    wordProd (dg ∘ w) (τ ∘ w) = 0 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : Subsingleton (Fin m) := ⟨fun a b => Fin.ext (by omega)⟩
    exact hij (Subsingleton.elim i j)
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  -- Build a permutation `σ` with `σ z0 = i` and `σ z1 = j`.
  let σ₁ : Equiv.Perm (Fin m) := Equiv.swap z0 i
  let σ₂ : Equiv.Perm (Fin m) := Equiv.swap (σ₁ z1) j
  let σ : Equiv.Perm (Fin m) := σ₁.trans σ₂
  have hσ0 : σ z0 = i := by
    dsimp [σ]
    rw [show σ₁ z0 = i from Equiv.swap_apply_left z0 i]
    by_cases h1 : σ₁ z1 = i
    · exfalso; exact hz01 (σ₁.injective (h1.trans (Equiv.swap_apply_left z0 i).symm)).symm
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hij
  have hσ1 : σ z1 = j := by
    dsimp [σ]
    exact Equiv.swap_apply_left _ _
  have hperm := wordProd_perm (dg ∘ w) (τ ∘ w)
    (fun x y => hP.comm _ _ _ _ (hτ _) (hτ _)) σ
  have hzero : wordProd (dg ∘ w ∘ σ) (τ ∘ w ∘ σ) = 0 := by
    rw [wordProd_def]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc]
    have h0' : (τ ∘ w ∘ σ) 0 = τ (w i) := by
      change τ (w (σ z0)) = τ (w i); rw [hσ0]
    have h1' : (τ ∘ w ∘ σ) (Fin.succ 0) = τ (w i) := by
      change τ (w (σ z1)) = τ (w i); rw [hσ1, hw]
    rw [h0', h1']
    have hmem1 : τ (w i) ∈ P (1 : ℤ) := by
      have hcast : ((dg (w i) : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
        obtain ⟨k, hk⟩ := hodd
        rw [hk]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      simpa [hcast] using hτ (w i)
    rw [odd_sq_eq_zero hP hmem1, zero_mul, smul_zero]
  have hinv := congrArg (bulkKoszulSign (dg ∘ w) σ • ·) hperm
  rw [smul_smul, bulkKoszulSign_mul_self, one_smul] at hinv
  change wordProd ((dg ∘ w) ∘ σ) ((τ ∘ w) ∘ σ) = 0 at hzero
  rw [← hinv, hzero, smul_zero]

/-- An exponential word sum `(m!)⁻¹ wordSum` of a graded-symmetric evaluation equals the sum over
all degree-`m` finitely supported monomials of the sorted monomial product times
`descendantBulkCoefficient`. -/
theorem wordSum_eq_sum_finsupp_descendantBulkCoefficient
    {Λ S : Type*} [Fintype Λ] [LinearOrder Λ] [Ring S] [Algebra ℂ S]
    {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) (dg : Λ → ℤ) (τ : Λ → S)
    (hτ : ∀ l, τ l ∈ P (dg l)) (C : List Λ → ℂ)
    (hperm : ∀ (n : ℕ) (w : Fin n → Λ) (σ : Equiv.Perm (Fin n)),
      C (List.ofFn (w ∘ σ)) = (bulkKoszulSign (dg ∘ w) σ : ℂ) * C (List.ofFn w))
    (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) •
        wordSum dg m (fun w => algebraMap ℂ S (C (List.ofFn w))) τ =
      ∑ μ ∈ (Finset.univ : Finset (Fin m → Λ)).image (fun w => ∑ i : Fin m, Finsupp.single (w i) 1),
        ((μ.support.sort (· ≤ ·)).map fun j => τ j ^ μ j).prod *
          algebraMap ℂ S (descendantBulkCoefficient (fun j => decide (Odd (dg j))) μ C) := by
  classical
  let fib : (Fin m → Λ) → (Λ →₀ ℕ) := fun w => ∑ i : Fin m, Finsupp.single (w i) 1
  have hfib_ms : ∀ w : Fin m → Λ, (fib w).toMultiset = Finset.univ.val.map w := by
    intro w
    simp only [fib, map_sum, Finsupp.toMultiset_single, one_smul]
    change (Finset.univ.val.map ((fun x : Λ => ({x} : Multiset Λ)) ∘ w)).sum = Finset.univ.val.map w
    rw [← Multiset.map_map (f := w) (g := fun x : Λ => ({x} : Multiset Λ))]
    induction (Finset.univ.val.map w) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [wordSum_def, ← Finset.sum_fiberwise_of_maps_to (g := fib)
    (t := (Finset.univ : Finset (Fin m → Λ)).image fib)
    (fun w _ => Finset.mem_image_of_mem fib (Finset.mem_univ w)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hμ
  set μ := fib w₁ with hμdef
  by_cases hrep : ∃ j ∈ μ.support, decide (Odd (dg j)) = true ∧ 1 < μ j
  · rw [descendantBulkCoefficient_of_repeated _ μ C hrep, map_zero, mul_zero]
    rw [Finset.sum_eq_zero, smul_zero]
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨j, -, hodd_b, hlt⟩ := hrep
    have hodd : Odd (dg j) := of_decide_eq_true hodd_b
    have hcard : 1 < (Finset.univ.filter (fun i : Fin m => w i = j)).card := by
      have hcnt : μ j = (Finset.univ.filter (fun i : Fin m => w i = j)).card := by
        have hw2 : fib w = μ := hw.2
        rw [← hw2, ← Finsupp.count_toMultiset, hfib_ms w, Multiset.count_map]
        change (Finset.univ.filter (fun a : Fin m => j = w a)).card = _
        congr 1
        ext a
        simp [eq_comm]
      omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_filter] at hi₁ hi₂
    have hwi : w i₁ = w i₂ := hi₁.2.trans hi₂.2.symm
    have hodd' : Odd (dg (w i₁)) := by rw [hi₁.2]; exact hodd
    rw [wordProd_eq_zero_of_repeated_odd hP dg τ hτ w hne hwi hodd', zero_mul]
  · have hsqm : ∀ j ∈ μ.support, decide (Odd (dg j)) = true → μ j ≤ 1 := by
      intro j hj hodd
      by_contra hlt
      exact hrep ⟨j, hj, hodd, Nat.lt_of_not_le hlt⟩
    let l₀ : List Λ := μ.toMultiset.sort (· ≤ ·)
    have hl₀_len : l₀.length = m := by
      have h1 : l₀.length = Multiset.card μ.toMultiset := Multiset.length_sort _
      rw [h1, hμdef, hfib_ms w₁, Multiset.card_map, Finset.card_val, Finset.card_univ,
        Fintype.card_fin]
    let w₀ : Fin m → Λ := fun i => l₀.get ⟨i.val, by rw [hl₀_len]; exact i.isLt⟩
    have hw₀_list : List.ofFn w₀ = l₀ := by
      apply List.ext_getElem
      · simp [hl₀_len]
      · intro i hi1 hi2
        simp [w₀]
    have hw₀_ms : Finset.univ.val.map w₀ = μ.toMultiset := by
      have hfin : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
        ext i
        simp [List.count_eq_one_of_mem (List.nodup_finRange m)]
      have h1 : Finset.univ.val.map w₀ = (List.ofFn w₀ : Multiset Λ) := by
        rw [List.ofFn_eq_map, hfin]
        rfl
      rw [h1, hw₀_list, Multiset.sort_eq]
    have hterm : ∀ w ∈ (Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ),
        wordProd (dg ∘ w) (τ ∘ w) * algebraMap ℂ S (C (List.ofFn w)) =
          wordProd (dg ∘ w₀) (τ ∘ w₀) * algebraMap ℂ S (C l₀) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hms_eq : Finset.univ.val.map w = Finset.univ.val.map w₀ := by
        rw [← hfib_ms w, hw.2, hw₀_ms]
      obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_occCount_eq (u := w) (v := w₀) fun y => by
        rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ, hms_eq]
      have hw_eq : w = w₀ ∘ σ := hσ.symm
      rw [hw_eq, ← Function.comp_assoc dg w₀ σ, ← Function.comp_assoc τ w₀ σ,
        wordProd_perm (dg ∘ w₀) (τ ∘ w₀) (fun x y => hP.comm _ _ _ _ (hτ _) (hτ _)) σ,
        hperm m w₀ σ, hw₀_list, map_mul, map_intCast, ← zsmul_eq_mul, smul_mul_assoc,
        mul_smul_comm, smul_smul, bulkKoszulSign_mul_self, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    -- Compute the cardinality of the fiber `{w | fib w = μ}`.
    have hcard : ((Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ)).card *
        (μ.prod fun _ n => n.factorial) = m.factorial := by
      have hmaps : ∀ σ : Equiv.Perm (Fin m),
          w₀ ∘ σ ∈ (Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ) := by
        intro σ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Finsupp.ext
        intro y
        rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset]
        congr 1
        rw [hfib_ms (w₀ ∘ σ), ← hw₀_ms]
        change (Finset.univ.val.map (w₀ ∘ σ)) = Finset.univ.val.map w₀
        rw [← Multiset.map_map]
        congr 1
        have hval : (Finset.univ.map σ.toEmbedding).val = Finset.univ.val.map σ := Finset.map_val _ _
        rw [← hval, Finset.univ_map_equiv_to_embedding]
      have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (t := (Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ))
        (f := fun σ : Equiv.Perm (Fin m) => w₀ ∘ σ) (fun σ _ => Finset.mem_coe.mpr (hmaps σ))
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
      have hfibcard : ∀ w ∈ (Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ),
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => w₀ ∘ σ = w)).card =
            μ.prod fun _ n => n.factorial := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hw_ms : Finset.univ.val.map w = μ.toMultiset := by
          rw [← hfib_ms w, hw.2]
        have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => w₀ ∘ σ = w)).card =
            Nat.card {σ : Equiv.Perm (Fin m) // ∀ i, w₀ (σ i) = w i} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          exact congrArg Finset.card (Finset.filter_congr fun σ _ => funext_iff)
        rw [h1, Nat.card_subtype_equiv_of_map_univ_eq hw_ms hw₀_ms]
        have htoFinset : μ.toMultiset.toFinset = μ.support := by
          ext y; simp
        rw [htoFinset]
        show (∏ y ∈ μ.support, (μ.toMultiset.count y).factorial) = μ.prod fun _ n => n.factorial
        rw [Finsupp.prod]
        refine Finset.prod_congr rfl fun y _ => ?_
        rw [Finsupp.count_toMultiset]
      rw [Finset.sum_congr rfl hfibcard, Finset.sum_const, smul_eq_mul] at hsum
      exact hsum.symm
    have hcardC : (((Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ)).card : ℂ) *
        (μ.prod fun _ n => (n.factorial : ℂ)) = (m.factorial : ℂ) := by
      have hcast : (((((Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ)).card *
          (μ.prod fun _ n => n.factorial)) : ℕ) : ℂ) = ((m.factorial : ℕ) : ℂ) :=
        congrArg Nat.cast hcard
      simpa [Finsupp.prod, Nat.cast_prod] using hcast
    have hne_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne_p : (μ.prod fun _ n => (n.factorial : ℂ)) ≠ 0 := by
      rw [Finsupp.prod, Finset.prod_ne_zero_iff]
      intro a _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hscalar : (m.factorial : ℂ)⁻¹ *
        (((Finset.univ : Finset (Fin m → Λ)).filter (fun w => fib w = μ)).card : ℂ) =
        (μ.prod fun _ n => (n.factorial : ℂ))⁻¹ := by
      apply (inv_mul_eq_iff_eq_mul₀ hne_m).mpr
      rw [← hcardC, mul_assoc, mul_inv_cancel₀ hne_p, mul_one]
    rw [hscalar]
    have hsym := adjacent_swap_of_perm_koszul dg C hperm
    rw [descendantBulkCoefficient_eq_sorted (fun j => decide (Odd (dg j))) C hsym μ hsqm]
    rw [wordProd_def, ← List.map_ofFn, hw₀_list, ← monomialListProd_eq_sorted τ μ]
    have hodd_eq : oddCount (dg ∘ w₀) =
        μ.toMultiset.countP (fun j => decide (Odd (dg j)) = true) := by
      rw [oddCount_def, ← hw₀_ms, Multiset.countP_map]
      change (∑ i : Fin m, if Odd (dg (w₀ i)) then 1 else 0) =
        (Finset.univ.filter (fun a : Fin m => decide (Odd (dg (w₀ a))) = true)).card
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hodd_eq, Nat.choose_two_right]
    simp only [Rat.smul_def, map_mul, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm]
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
    congr 1
    simp only [Finsupp.prod]
    have hpow : ∀ k : ℕ, (((-1 : ℚ) ^ k : ℚ) : ℂ) = (-1 : ℂ) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Rat.cast_mul, ih, Rat.cast_neg, Rat.cast_one]
    push_cast
    rw [hpow, mul_comm]

end HodgeAtoms.QRR
