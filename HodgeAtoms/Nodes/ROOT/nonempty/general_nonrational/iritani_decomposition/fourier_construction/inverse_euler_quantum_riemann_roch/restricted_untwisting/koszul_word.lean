module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- The number of odd entries of a word of degrees. -/
def oddCount {m : ℕ} (e : Fin m → ℤ) : ℕ := ∑ i, if Odd (e i) then 1 else 0

theorem oddCount_def {m : ℕ} (e : Fin m → ℤ) :
    oddCount e = ∑ i, if Odd (e i) then 1 else 0 := by rfl

theorem oddCount_comp_perm {m : ℕ} (e : Fin m → ℤ) (σ : Equiv.Perm (Fin m)) :
    oddCount (e ∘ σ) = oddCount e := by
  rw [oddCount_def, oddCount_def]
  exact Equiv.sum_comp σ fun i => if Odd (e i) then 1 else 0

theorem oddCount_cons {m : ℕ} (a : ℤ) (e : Fin m → ℤ) :
    oddCount (Fin.cons a e : Fin (m + 1) → ℤ) = (if Odd a then 1 else 0) + oddCount e := by
  rw [oddCount_def, oddCount_def, Fin.sum_univ_succ]
  simp

/-- The product of a word of super-commuting elements `g_i` of degrees `e_i`, with the Koszul sign
of moving every `g_j` to the left past classes of degrees `e_0, …, e_(j-1)`. -/
def wordProd {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S) : S :=
  ((-1 : ℤ) ^ (oddCount e).choose 2) • (List.ofFn g).prod

theorem wordProd_def {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S) :
    wordProd e g = ((-1 : ℤ) ^ (oddCount e).choose 2) • (List.ofFn g).prod := by rfl

/-- Elements `x`, `y` of degrees `a`, `b` commute up to the Koszul sign. -/
def SuperCommute {S : Type*} [Ring S] (a b : ℤ) (x y : S) : Prop :=
  x * y = (if Odd a ∧ Odd b then (-1 : ℤ) else 1) • (y * x)

theorem superCommute_iff {S : Type*} [Ring S] (a b : ℤ) (x y : S) :
    SuperCommute a b x y ↔ x * y = (if Odd a ∧ Odd b then (-1 : ℤ) else 1) • (y * x) :=
  Iff.rfl

theorem wordProd_zero {S : Type*} [Ring S] (e : Fin 0 → ℤ) (g : Fin 0 → S) :
    wordProd e g = 1 := by
  simp [wordProd_def, oddCount_def]

theorem wordProd_cons {S : Type*} [Ring S] {m : ℕ} (a : ℤ) (e : Fin m → ℤ) (x : S)
    (g : Fin m → S) :
    wordProd (Fin.cons a e : Fin (m + 1) → ℤ) (Fin.cons x g : Fin (m + 1) → S) =
      (if Odd a then (-1 : ℤ) ^ oddCount e else 1) • (x * wordProd e g) := by
  rw [wordProd_def, wordProd_def, oddCount_cons, List.ofFn_succ, List.prod_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_smul_comm, smul_smul]
  congr 1
  split_ifs with h
  · rw [add_comm 1, Nat.choose_succ_succ' (oddCount e) 1, Nat.choose_one_right, pow_add]
  · simp

theorem wordProd_perm {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S)
    (hc : ∀ x y, SuperCommute (e x) (e y) (g x) (g y)) (σ : Equiv.Perm (Fin m)) :
    wordProd (e ∘ σ) (g ∘ σ) = bulkKoszulSign e σ • wordProd e g := by
  rw [wordProd_def, wordProd_def, oddCount_comp_perm]
  have h := list_prod_ofFn_perm_koszul e g hc σ
  rw [show (List.ofFn (g ∘ σ)).prod = (List.ofFn fun i => g (σ i)).prod from rfl, h]
  exact smul_comm _ _ _

theorem bulkKoszulSign_mul_self {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ} (l : Fin m → J) :
    bulkKoszulSign w l * bulkKoszulSign w l = 1 := by
  unfold bulkKoszulSign
  rw [← mul_pow]
  simp

theorem wordProd_congr_parity {S : Type*} [Ring S] {m : ℕ} (e e' : Fin m → ℤ) (g : Fin m → S)
    (h : ∀ i, Odd (e i) ↔ Odd (e' i)) : wordProd e g = wordProd e' g := by
  rw [wordProd_def, wordProd_def, oddCount_def, oddCount_def]
  simp only [h]

/-! ### Slots -/

theorem prod_ofFn_update_add {S : Type*} [Ring S] : ∀ {m : ℕ} (g : Fin m → S) (r : Fin m) (x y : S),
    (List.ofFn (Function.update g r (x + y))).prod =
      (List.ofFn (Function.update g r x)).prod + (List.ofFn (Function.update g r y)).prod
  | 0, _, r, _, _ => r.elim0
  | m + 1, g, r, x, y => by
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [List.ofFn_succ, add_mul]
    · have hs : ∀ z : S, (fun i : Fin m => Function.update g r.succ z i.succ) =
          Function.update (fun i => g i.succ) r z := fun z =>
        Function.update_comp_eq_of_injective g (Fin.succ_injective m) r z
      have h0 : ∀ z : S, Function.update g r.succ z 0 = g 0 := fun z =>
        Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
      simp only [List.ofFn_succ, List.prod_cons, hs, h0]
      rw [prod_ofFn_update_add (fun i => g i.succ) r x y, mul_add]

theorem prod_ofFn_update_mul {S : Type*} [Ring S] (c : S) (hc : ∀ s, c * s = s * c) :
    ∀ {m : ℕ} (g : Fin m → S) (r : Fin m) (x : S),
    (List.ofFn (Function.update g r (c * x))).prod =
      c * (List.ofFn (Function.update g r x)).prod
  | 0, _, r, _ => r.elim0
  | m + 1, g, r, x => by
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [List.ofFn_succ, mul_assoc]
    · have hs : ∀ z : S, (fun i : Fin m => Function.update g r.succ z i.succ) =
          Function.update (fun i => g i.succ) r z := fun z =>
        Function.update_comp_eq_of_injective g (Fin.succ_injective m) r z
      have h0 : ∀ z : S, Function.update g r.succ z 0 = g 0 := fun z =>
        Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
      simp only [List.ofFn_succ, List.prod_cons, hs, h0]
      rw [prod_ofFn_update_mul c hc (fun i => g i.succ) r x, ← mul_assoc, ← hc, mul_assoc]

/-- The word product is additive in each slot. -/
def wordProdSlot {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S) (r : Fin m) :
    S →+ S :=
  AddMonoidHom.mk' (fun x => wordProd e (Function.update g r x)) fun x y => by
    rw [wordProd_def, wordProd_def, wordProd_def, prod_ofFn_update_add, smul_add]

theorem wordProdSlot_apply {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S)
    (r : Fin m) (x : S) : wordProdSlot e g r x = wordProd e (Function.update g r x) := by rfl

theorem wordProd_update_mul {S : Type*} [Ring S] (c : S) (hc : ∀ s, c * s = s * c) {m : ℕ}
    (e : Fin m → ℤ) (g : Fin m → S) (r : Fin m) (x : S) :
    wordProd e (Function.update g r (c * x)) = c * wordProd e (Function.update g r x) := by
  rw [wordProd_def, wordProd_def, prod_ofFn_update_mul c hc, mul_smul_comm]

/-- Leibniz rule for a list product. -/
theorem derivation_prod_ofFn {S : Type*} [Ring S] (D : S →+ S)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    ∀ {m : ℕ} (g : Fin m → S), D (List.ofFn g).prod =
      ∑ r, (List.ofFn (Function.update g r (D (g r)))).prod
  | 0, _ => by
    have h := hD 1 1
    simp only [mul_one, one_mul] at h
    have h1 : D 1 = 0 := by simpa using h
    simpa using h1
  | m + 1, g => by
    have hs : ∀ (r : Fin m) (z : S), (fun i : Fin m => Function.update g r.succ z i.succ) =
        Function.update (fun i => g i.succ) r z := fun r z =>
      Function.update_comp_eq_of_injective g (Fin.succ_injective m) r z
    have h0 : ∀ (r : Fin m) (z : S), Function.update g r.succ z 0 = g 0 := fun r z =>
      Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
    rw [Fin.sum_univ_succ]
    simp only [List.ofFn_succ, List.prod_cons, hs, h0]
    rw [hD, derivation_prod_ofFn D hD (fun i => g i.succ), Finset.mul_sum]
    simp

theorem derivation_wordProd {S : Type*} [Ring S] (D : S →+ S)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S) :
    D (wordProd e g) = ∑ r, wordProd e (Function.update g r (D (g r))) := by
  simp only [wordProd_def]
  rw [map_zsmul, derivation_prod_ofFn D hD, Finset.smul_sum]

/-! ### Splitting a word along a subset -/

/-- The number of pairs `j < i`, `i ∈ I`, `j ∈ K`, of odd entries. -/
def inversionCount {m : ℕ} (e : Fin m → ℤ) (I K : Finset (Fin m)) : ℕ :=
  ∑ i ∈ I, ∑ j ∈ K, if j < i ∧ Odd (e i) ∧ Odd (e j) then 1 else 0

theorem inversionCount_def {m : ℕ} (e : Fin m → ℤ) (I K : Finset (Fin m)) :
    inversionCount e I K = ∑ i ∈ I, ∑ j ∈ K, if j < i ∧ Odd (e i) ∧ Odd (e j) then 1 else 0 := by
  rfl

theorem sort_insert_max {m : ℕ} (A : Finset (Fin m)) (x : Fin m) (hx : ∀ y ∈ A, y < x) :
    (insert x A).sort (· ≤ ·) = A.sort (· ≤ ·) ++ [x] := by
  have hxA : x ∉ A := fun h => lt_irrefl _ (hx x h)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact (hx a ((Finset.mem_sort _).mp ha)).le
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr fun a => ?_
    · rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact (hx a ((Finset.mem_sort _).mp ha)).ne
    · simp [or_comm]

theorem prod_mul_superCommute {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S)
    (hc : ∀ x y, SuperCommute (e x) (e y) (g x) (g y)) (x : Fin m) (l : List (Fin m)) :
    (l.map g).prod * g x =
      ((-1 : ℤ) ^ (l.map fun j => if Odd (e x) ∧ Odd (e j) then 1 else 0).sum) •
        (g x * (l.map g).prod) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc,
      (superCommute_iff _ _ _ _).mp (hc y x), smul_mul_assoc, smul_smul, List.map_cons,
      List.sum_cons, pow_add, mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    by_cases h : Odd (e x) ∧ Odd (e y)
    · rw [ite_eq_left h, ite_eq_left h.symm, pow_one]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, pow_zero]

theorem prod_sort_split {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S)
    (hc : ∀ x y, SuperCommute (e x) (e y) (g x) (g y)) (A : Finset (Fin m)) :
    ∀ I ⊆ A, ((A.sort (· ≤ ·)).map g).prod = ((-1 : ℤ) ^ inversionCount e I (A \ I)) •
      (((I.sort (· ≤ ·)).map g).prod * (((A \ I).sort (· ≤ ·)).map g).prod) := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro I hI
    rw [Finset.subset_empty] at hI
    subst hI
    simp [inversionCount_def]
  | insert x A hx ih =>
    intro I hI
    have hxA : x ∉ A := fun h => lt_irrefl _ (hx x h)
    by_cases hxI : x ∈ I
    · obtain ⟨I', hxI', rfl⟩ : ∃ I', x ∉ I' ∧ insert x I' = I :=
        ⟨I.erase x, Finset.notMem_erase _ _, Finset.insert_erase hxI⟩
      have hI' : I' ⊆ A := fun y hy => by
        rcases Finset.mem_insert.mp (hI (Finset.mem_insert_of_mem hy)) with rfl | h
        · exact absurd hy hxI'
        · exact h
      have hd : insert x A \ insert x I' = A \ I' := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h | h, h1, h2⟩
          · exact absurd h h1
          · exact ⟨h, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, fun h => hxA (h ▸ h1), h2⟩
      have hinv : inversionCount e (insert x I') (A \ I') =
          (((A \ I').sort (· ≤ ·)).map fun j => if Odd (e x) ∧ Odd (e j) then 1 else 0).sum +
            inversionCount e I' (A \ I') := by
        rw [inversionCount_def, Finset.sum_insert hxI', ← inversionCount_def]
        congr 1
        rw [((Finset.sort_perm_toList (A \ I') (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [hx j (Finset.mem_sdiff.mp hj).1, true_and]
      rw [hd, sort_insert_max A x hx, sort_insert_max I' x fun y hy => hx y (hI' hy),
        List.map_append, List.map_append, List.prod_append, List.prod_append, ih I' hI', hinv]
      simp only [List.map_cons, List.map_nil, List.prod_singleton]
      rw [smul_mul_assoc, mul_assoc, prod_mul_superCommute e g hc x, mul_smul_comm, smul_smul,
        pow_add, ← mul_assoc, mul_comm ((-1 : ℤ) ^ inversionCount e I' (A \ I'))]
    · have hI' : I ⊆ A := fun y hy => by
        rcases Finset.mem_insert.mp (hI hy) with rfl | h
        · exact absurd hy hxI
        · exact h
      have hd : insert x A \ I = insert x (A \ I) := Finset.insert_sdiff_of_notMem _ hxI
      have hxd : x ∉ A \ I := fun h => hxA (Finset.mem_sdiff.mp h).1
      have hinv : inversionCount e I (insert x (A \ I)) = inversionCount e I (A \ I) := by
        rw [inversionCount_def, inversionCount_def]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_insert hxd, ite_eq_right fun h => absurd h.1 (hx i (hI' hi)).not_gt, zero_add]
      rw [hd, sort_insert_max A x hx, sort_insert_max (A \ I) x fun y hy =>
        hx y (Finset.mem_sdiff.mp hy).1, List.map_append, List.map_append, List.prod_append,
        List.prod_append, ih I hI', hinv, smul_mul_assoc, mul_assoc]

theorem ofFn_orderEmbOfFin {α : Type*} {m : ℕ} (g : Fin m → α) (I : Finset (Fin m)) :
    List.ofFn (fun i => g (I.orderEmbOfFin rfl i)) = (I.sort (· ≤ ·)).map g := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp [Finset.orderEmbOfFin_apply]

theorem oddCount_split {m : ℕ} (e : Fin m → ℤ) (I : Finset (Fin m)) :
    oddCount e = oddCount (fun i => e (I.orderEmbOfFin rfl i)) +
      oddCount (fun i => e (Iᶜ.orderEmbOfFin rfl i)) := by
  have h : ∀ K : Finset (Fin m), oddCount (fun i => e (K.orderEmbOfFin rfl i)) =
      ∑ i ∈ K, if Odd (e i) then 1 else 0 := fun K => by
    rw [oddCount_def]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ K rfl]
    rw [Finset.sum_map]
    rfl
  rw [h, h, oddCount_def, Finset.sum_add_sum_compl]

theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (a + b) 1, Nat.choose_succ_succ' b 1, ih]
    simp only [Nat.choose_one_right]
    ring

/-- A word product is, up to the sign of the shuffle, the product of the word products over a subset
and over its complement. -/
theorem wordProd_split {S : Type*} [Ring S] {m : ℕ} (e : Fin m → ℤ) (g : Fin m → S)
    (hc : ∀ x y, SuperCommute (e x) (e y) (g x) (g y)) (I : Finset (Fin m)) :
    wordProd e g = ((-1 : ℤ) ^ inversionCount e I Iᶜ *
        (-1) ^ (oddCount (fun i => e (I.orderEmbOfFin rfl i)) *
          oddCount (fun i => e (Iᶜ.orderEmbOfFin rfl i)))) •
      (wordProd (fun i => e (I.orderEmbOfFin rfl i)) (fun i => g (I.orderEmbOfFin rfl i)) *
        wordProd (fun i => e (Iᶜ.orderEmbOfFin rfl i)) (fun i => g (Iᶜ.orderEmbOfFin rfl i))) := by
  have h := prod_sort_split e g hc Finset.univ I (Finset.subset_univ _)
  have hu : ((Finset.univ : Finset (Fin m)).sort (· ≤ ·)).map g = List.ofFn g := by
    rw [Fin.sort_univ, List.ofFn_eq_map]
  rw [hu, ← Finset.compl_eq_univ_sdiff] at h
  rw [wordProd_def, h, oddCount_split e I, choose_two_add]
  simp only [wordProd_def, ofFn_orderEmbOfFin, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

end HodgeAtoms.QRR
