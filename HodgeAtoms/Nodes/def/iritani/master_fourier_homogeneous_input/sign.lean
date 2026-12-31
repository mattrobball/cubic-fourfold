module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.List.Permutation

public section

namespace HodgeAtoms

variable {J I : Type*} [LinearOrder J] [LinearOrder I] (e : J ≃ I) (oddI : I → Bool)

/-- Discordance indicator of two coordinates: `1` when both are odd and their
orders in `J` and in `I` (via `e`) disagree, else `0`. -/
def monomialDiscordance (x y : J) : ℕ :=
  if oddI (e x) && oddI (e y) &&
      (decide (x < y) && decide (e y < e x) || decide (y < x) && decide (e x < e y)) then
    1
  else
    0

/-- The total discordance of a list: the sum over pairs of positions of the
discordance indicator. -/
def monomialDiscordanceSum : List J → ℕ
  | [] => 0
  | x :: xs => (xs.map (monomialDiscordance e oddI x)).sum + monomialDiscordanceSum xs

/-- The sign comparing the order of the odd coordinates of a monomial in `J`
with their order along `e` in `I`: `(-1)` to the number of discordant odd pairs. -/
def monomialEpsilonSign (m : J →₀ ℕ) : ℤ :=
  (-1) ^ monomialDiscordanceSum e oddI m.toMultiset.sort

/-- The discordance sum of the empty list is zero. -/
theorem monomialDiscordanceSum_nil : monomialDiscordanceSum e oddI [] = 0 := by
  rfl

theorem monomialEpsilonSign_eq (m : J →₀ ℕ) :
    monomialEpsilonSign e oddI m =
      (-1) ^ monomialDiscordanceSum e oddI m.toMultiset.sort := by
  unfold monomialEpsilonSign
  rfl

theorem monomialDiscordanceSum_append (l₁ l₂ : List J) :
    monomialDiscordanceSum e oddI (l₁ ++ l₂) =
      monomialDiscordanceSum e oddI l₁ + monomialDiscordanceSum e oddI l₂ +
        (l₁.map fun x => (l₂.map (monomialDiscordance e oddI x)).sum).sum := by
  induction l₁ with
  | nil => simp [monomialDiscordanceSum]
  | cons x xs ih =>
    simp only [List.cons_append, monomialDiscordanceSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]
    omega

theorem monomialDiscordance_symm (x y : J) :
    monomialDiscordance e oddI x y = monomialDiscordance e oddI y x := by
  by_cases hx : oddI (e x) = true <;> by_cases hy : oddI (e y) = true <;>
    rcases lt_trichotomy x y with h | h | h <;>
    rcases lt_trichotomy (e x) (e y) with h2 | h2 | h2 <;>
    simp [monomialDiscordance, hx, hy, h, h2, or_comm, and_comm] <;> omega

theorem monomialDiscordanceSum_perm {l₁ l₂ : List J} (h : List.Perm l₁ l₂) :
    monomialDiscordanceSum e oddI l₁ = monomialDiscordanceSum e oddI l₂ := by
  induction h with
  | nil => rfl
  | cons x hperm ih =>
    simp only [monomialDiscordanceSum, List.map_cons, List.sum_cons, ih]
    rw [(hperm.map (monomialDiscordance e oddI x)).sum_eq]
  | swap x y xs =>
    simp only [monomialDiscordanceSum, List.map_cons, List.sum_cons,
      monomialDiscordance_symm e oddI x y]
    omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- The inversion count appearing in `descendantBulkCoefficient`, as a recursive
function on lists. -/
def monomialInversionCount (odd : J → Bool) : List J → ℕ
  | [] => 0
  | x :: xs => (if odd x then xs.countP (fun y => odd y && decide (y < x)) else 0) +
      monomialInversionCount odd xs

theorem monomialInversionCount_eq_tails (odd : J → Bool) (w : List J) :
    monomialInversionCount odd w =
      (w.tails.map fun tail =>
        match tail with
        | [] => 0
        | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i)) else 0).sum := by
  induction w with
  | nil => simp [monomialInversionCount]
  | cons x xs ih =>
    rw [List.tails_cons]
    simp only [List.map_cons, List.sum_cons]
    show monomialInversionCount odd (x :: xs) = _ + _
    rw [monomialInversionCount, ih]

theorem negOnePow_eq_of_modEq {α : Type*} [Monoid α] [HasDistribNeg α] {a b : ℕ}
    (h : a ≡ b [MOD 2]) : (-1 : α) ^ a = (-1) ^ b := by
  have h2 : a % 2 = b % 2 := h
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := Nat.even_iff.mpr (by have := Nat.even_iff.mp ha; omega)
    rw [ha.neg_one_pow, hb.neg_one_pow]
  · have hb : Odd b := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ha; omega)
    rw [ha.neg_one_pow, hb.neg_one_pow]

theorem monomialDiscordance_add_indicator_modEq (x y : J) :
    monomialDiscordance e oddI x y +
      (if oddI (e x) && oddI (e y) && decide (y < x) then 1 else 0) ≡
    (if oddI (e x) && oddI (e y) && decide (e y < e x) then 1 else 0) [MOD 2] := by
  cases hx : oddI (e x) <;> cases hy : oddI (e y) <;>
    by_cases hxy : x < y <;> by_cases hyx : y < x <;>
    by_cases hex : e x < e y <;> by_cases hey : e y < e x <;>
    simp [monomialDiscordance, hx, hy, hxy, hyx, hex, hey] <;>
    first
      | exact absurd hxy (not_lt.mpr hyx.le)
      | exact absurd hyx (not_lt.mpr hxy.le)
      | exact absurd hex (not_lt.mpr hey.le)
      | exact absurd hey (not_lt.mpr hex.le)
      | exact absurd hex (by
          have hxy2 : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
          rw [← congrArg e hxy2]
          exact lt_irrefl _)
      | exact absurd hey (by
          have hxy2 : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
          rw [congrArg e hxy2]
          exact lt_irrefl _)
      | exact absurd hyx (by
          have h3 : e x = e y := le_antisymm (not_lt.mp hey) (not_lt.mp hex)
          have hxy2 : x = y := e.injective h3
          rw [hxy2]
          exact lt_irrefl _)
      | decide

theorem monomialInversionCount_head_modEq (x : J) (xs : List J) :
    (if oddI (e x) then xs.countP (fun y => oddI (e y) && decide (e y < e x)) else 0) +
      (if oddI (e x) then xs.countP (fun y => oddI (e y) && decide (y < x)) else 0) ≡
    (xs.map (monomialDiscordance e oddI x)).sum [MOD 2] := by
  cases hx : oddI (e x) with
  | true =>
    induction xs with
    | nil => exact Nat.ModEq.refl 0
    | cons y xs ih =>
      have hper := monomialDiscordance_add_indicator_modEq e oddI x y
      simp only [hx, Bool.true_and] at hper
      have hper2 : (monomialDiscordance e oddI x y +
          (if oddI (e y) && decide (y < x) then 1 else 0)) % 2 =
          (if oddI (e y) && decide (e y < e x) then 1 else 0) % 2 := hper
      have ih2 : ((xs.countP (fun y => oddI (e y) && decide (e y < e x))) +
          (xs.countP (fun y => oddI (e y) && decide (y < x)))) % 2 =
          ((xs.map (monomialDiscordance e oddI x)).sum) % 2 := ih
      simp only [hx, List.countP_cons, List.map_cons, List.sum_cons, if_true, eq_self_iff_true,
        ite_true]
      unfold Nat.ModEq
      omega
  | false =>
    have hz : ∀ y, monomialDiscordance e oddI x y = 0 := fun y => by
      simp [monomialDiscordance, hx]
    have hsum : (xs.map (monomialDiscordance e oddI x)).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons y ys ih2 => simp [hz y, ih2]
    simp only [hx, hsum, Bool.false_eq_true, if_false, add_zero]
    exact Nat.ModEq.refl 0

theorem monomialInversionCount_map_modEq (w : List J) :
    monomialInversionCount oddI (w.map e) ≡
      monomialInversionCount (fun j => oddI (e j)) w +
        monomialDiscordanceSum e oddI w [MOD 2] := by
  induction w with
  | nil => exact Nat.ModEq.refl 0
  | cons x xs ih =>
    have hhead := monomialInversionCount_head_modEq e oddI x xs
    have ih2 : (monomialInversionCount oddI (xs.map e)) % 2 =
        (monomialInversionCount (fun j => oddI (e j)) xs +
          monomialDiscordanceSum e oddI xs) % 2 := ih
    have hhead2 : ((if oddI (e x) then
        xs.countP (fun y => oddI (e y) && decide (e y < e x)) else 0) +
        (if oddI (e x) then xs.countP (fun y => oddI (e y) && decide (y < x)) else 0)) % 2 =
        ((xs.map (monomialDiscordance e oddI x)).sum) % 2 := hhead
    simp only [List.map_cons, monomialInversionCount, monomialDiscordanceSum, List.countP_map,
      Function.comp_def]
    unfold Nat.ModEq
    omega

/-- Transport of `descendantBulkCoefficient` along an equivalence of index
types: the coefficient over `I` of the pushed-forward monomial, for evaluations
compatible along `e`, is the epsilon sign times the coefficient over `J`. -/
theorem descendantBulkCoefficient_mapDomain_equiv {R : Type*} [AddCommGroup R] [Module ℚ R]
    (m : J →₀ ℕ) (hm : ∀ j, oddI (e j) = true → m j ≤ 1)
    (evalJ : List J → R) (evalI : List I → R)
    (heval : ∀ w : List J, evalI (w.map e) = evalJ w) :
    descendantBulkCoefficient oddI (m.mapDomain e) evalI =
      ((-1 : ℚ) ^ monomialDiscordanceSum e oddI m.toMultiset.sort) •
        descendantBulkCoefficient (fun j => oddI (e j)) m evalJ := by
  classical
  have hmI : ∀ a, oddI a = true → (m.mapDomain e) a ≤ 1 := by
    intro a ha
    obtain ⟨j, rfl⟩ := e.surjective a
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
    exact hm j ha
  have hnotJ : ¬ ∃ i ∈ m.support, (fun j => oddI (e j)) i = true ∧ 1 < m i := by
    rintro ⟨i, -, ho, hgt⟩
    exact absurd (hm i ho) (by omega)
  have hnotI : ¬ ∃ i ∈ (m.mapDomain e).support, oddI i = true ∧ 1 < (m.mapDomain e) i := by
    rintro ⟨i, -, ho, hgt⟩
    exact absurd (hmI i ho) (by omega)
  have hletterscoe : ((m.mapDomain e).toMultiset.toList : Multiset I) =
      ((m.toMultiset.toList.map e : List I) : Multiset I) := by
    rw [Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList,
      Finsupp.toMultiset_map]
  have hpermIJ : List.Perm (m.mapDomain e).toMultiset.toList
      (m.toMultiset.toList.map e) :=
    Multiset.coe_eq_coe.mp hletterscoe
  have hlen : (m.mapDomain e).toMultiset.toList.length =
      m.toMultiset.toList.length := by
    rw [hpermIJ.length_eq, List.length_map]
  have hoddCount : (m.mapDomain e).toMultiset.toList.countP oddI =
      m.toMultiset.toList.countP (fun j => oddI (e j)) := by
    rw [hpermIJ.countP_eq, List.countP_map, Function.comp_def]
  have hfinset : (m.mapDomain e).toMultiset.toList.permutations.toFinset =
      m.toMultiset.toList.permutations.toFinset.image (List.map e) := by
    ext w
    simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_image]
    constructor
    · intro hw
      refine ⟨w.map e.symm, ?_, ?_⟩
      · apply Multiset.coe_eq_coe.mp
        rw [← Multiset.map_coe, Multiset.coe_eq_coe.mpr hw, hletterscoe, ← Multiset.map_coe, Multiset.map_map]
        simp [Function.comp_def]
      · rw [List.map_map]
        simp [Function.comp_def]
    · rintro ⟨wJ, hwJ, rfl⟩
      apply Multiset.coe_eq_coe.mp
      rw [← Multiset.map_coe, Multiset.coe_eq_coe.mpr hwJ, Multiset.map_coe, ← hletterscoe]
  have hterm : ∀ w ∈ m.toMultiset.toList.permutations.toFinset,
      (-1 : ℚ) ^ ((m.mapDomain e).toMultiset.toList.countP oddI *
          ((m.mapDomain e).toMultiset.toList.countP oddI - 1) / 2 +
          ((w.map e).tails.map fun tail =>
            match tail with
            | [] => 0
            | i :: rest => if oddI i then
                rest.countP (fun j => oddI j && decide (j < i)) else 0).sum) • evalI (w.map e) =
      ((-1 : ℚ) ^ monomialDiscordanceSum e oddI m.toMultiset.sort) •
        ((-1 : ℚ) ^ (m.toMultiset.toList.countP (fun j => oddI (e j)) *
            (m.toMultiset.toList.countP (fun j => oddI (e j)) - 1) / 2 +
            (w.tails.map fun tail =>
              match tail with
              | [] => 0
              | i :: rest => if oddI (e i) then
                  rest.countP (fun j => oddI (e j) && decide (j < i)) else 0).sum) • evalJ w) := by
    intro w hw
    erw [← monomialInversionCount_eq_tails oddI (w.map e),
      ← monomialInversionCount_eq_tails (fun j => oddI (e j)) w]
    rw [heval w, hoddCount]
    have hdisc : monomialDiscordanceSum e oddI w =
        monomialDiscordanceSum e oddI m.toMultiset.sort := by
      apply monomialDiscordanceSum_perm e oddI
      apply Multiset.coe_eq_coe.mp
      rw [Multiset.coe_eq_coe.mpr (List.mem_permutations.mp (List.mem_toFinset.mp hw)),
        Multiset.coe_toList, Multiset.sort_eq]
    have hinv := monomialInversionCount_map_modEq e oddI w
    have hexp : (m.toMultiset.toList.countP (fun j => oddI (e j)) *
        (m.toMultiset.toList.countP (fun j => oddI (e j)) - 1) / 2 +
        monomialInversionCount oddI (w.map e)) ≡
        (m.toMultiset.toList.countP (fun j => oddI (e j)) *
          (m.toMultiset.toList.countP (fun j => oddI (e j)) - 1) / 2 +
          monomialInversionCount (fun j => oddI (e j)) w +
          monomialDiscordanceSum e oddI m.toMultiset.sort) [MOD 2] := by
      rw [← hdisc]
      refine (Nat.ModEq.add_left _ hinv).trans ?_
      rw [add_assoc]
    have hpow := negOnePow_eq_of_modEq (α := ℚ) hexp
    rw [hpow, pow_add, mul_smul, smul_comm]
  unfold descendantBulkCoefficient
  dsimp only
  rw [if_neg hnotI, if_neg hnotJ]
  rw [hlen, hfinset, Finset.sum_image (fun a _ b _ hab => by
      have h2 := congrArg (List.map e.symm) hab
      simpa [List.map_map, Function.comp_def] using h2)]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  erw [hterm w hw, smul_comm]
  rfl

/-- The cross inversion count between two lists for the Koszul sign weights `w`. -/
def monomialCrossCount (w : J → ℤ) (l₁ l₂ : List J) : ℕ :=
  (l₁.map fun x => l₂.countP (fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x))).sum

theorem bulkKoszulSign_append_sorted (w : J → ℤ) {l₁ l₂ : List J}
    (hl₁ : l₁.Pairwise (· ≤ ·)) :
    bulkKoszulSign w (l₁ ++ l₂).get =
      (-1 : ℤ) ^ monomialCrossCount w l₁ l₂ * bulkKoszulSign w l₂.get := by
  induction l₁ with
  | nil => simp [monomialCrossCount]
  | cons x xs ih =>
    have htail : (fun i => ((x :: (xs ++ l₂)).get i.succ)) = (xs ++ l₂).get := by
      funext i
      simp
    have hhead : ((x :: (xs ++ l₂)).get) 0 = x := by simp
    have hpair := (List.pairwise_cons.mp hl₁).2
    have hgt : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hl₁).1
    have hcount0 : xs.countP (fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      simp [not_lt.mpr (hgt y hy)]
    rw [List.cons_append, bulkKoszulSign_succ w ((x :: (xs ++ l₂)).get), htail, hhead,
      List.ofFn_get, List.countP_append, hcount0, zero_add, ih hpair]
    simp only [monomialCrossCount, List.map_cons, List.sum_cons]
    rw [← mul_assoc, ← pow_add]

/-- The sign identity comparing the Koszul sign of a concatenation of sorted
monomial words in `J` with the product of the epsilon signs and the Koszul sign
in `I`. -/
theorem monomialEpsilonSign_mul_bulkKoszulSign_append (m₁ m₂ : J →₀ ℕ)
    (hm : ∀ j, oddI (e j) = true → (m₁ + m₂) j ≤ 1) :
    monomialEpsilonSign e oddI (m₁ + m₂) *
      bulkKoszulSign (fun j => if oddI (e j) then 1 else 0)
        (m₁.toMultiset.sort ++ m₂.toMultiset.sort).get =
    monomialEpsilonSign e oddI m₁ * monomialEpsilonSign e oddI m₂ *
      bulkKoszulSign (fun a => if oddI a then 1 else 0)
        ((m₁.mapDomain e).toMultiset.sort ++ (m₂.mapDomain e).toMultiset.sort).get := by
  classical
  have hoddJ : ∀ x : J, Odd (if oddI (e x) then (1 : ℤ) else 0) ↔
      oddI (e x) = true := by
    intro x
    by_cases h : oddI (e x) = true <;> simp [h]
  have hoddI' : ∀ a : I, Odd (if oddI a then (1 : ℤ) else 0) ↔
      oddI a = true := by
    intro a
    by_cases h : oddI a = true <;> simp [h]
  have hper : ∀ (x : J) (l : List J),
      (l.countP (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
          Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ y < x)) +
        (l.map (monomialDiscordance e oddI x)).sum) ≡
      l.countP (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
          Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x)) [MOD 2] := by
    intro x l
    induction l with
    | nil => exact Nat.ModEq.refl 0
    | cons y ys ih =>
      have h1 := monomialDiscordance_add_indicator_modEq e oddI x y
      have hdecJ : decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
          Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ y < x) =
          (oddI (e x) && oddI (e y) && decide (y < x)) := by
        by_cases hx : oddI (e x) = true <;> by_cases hy : oddI (e y) = true <;>
          by_cases hlt : y < x <;> simp [hx, hy, hlt, hoddJ x, hoddJ y]
      have hdecI : decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
          Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x) =
          (oddI (e x) && oddI (e y) && decide (e y < e x)) := by
        by_cases hx : oddI (e x) = true <;> by_cases hy : oddI (e y) = true <;>
          by_cases hlt : e y < e x <;> simp [hx, hy, hlt, hoddI' (e x), hoddI' (e y)]
      have h12 : (monomialDiscordance e oddI x y +
          (if oddI (e x) && oddI (e y) && decide (y < x) then 1 else 0)) % 2 =
          (if oddI (e x) && oddI (e y) && decide (e y < e x) then 1 else 0) % 2 := h1
      have ih2 : ((ys.countP (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
            Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ y < x)) +
          (ys.map (monomialDiscordance e oddI x)).sum)) % 2 =
          (ys.countP (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
            Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x))) % 2 := ih
      simp only [List.countP_cons, List.map_cons, List.sum_cons, hdecJ, hdecI]
      unfold Nat.ModEq
      omega
  have houter : ∀ (l₁ : List J),
      ((l₁.map fun x => m₂.toMultiset.sort.countP
          (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
            Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ y < x))).sum +
        (l₁.map fun x => (m₂.toMultiset.sort.map (monomialDiscordance e oddI x)).sum).sum) ≡
      (l₁.map fun x => m₂.toMultiset.sort.countP
          (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
            Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x))).sum [MOD 2] := by
    intro l₁
    induction l₁ with
    | nil => exact Nat.ModEq.refl 0
    | cons x xs ih =>
      have h1 := hper x m₂.toMultiset.sort
      have h12 : ((m₂.toMultiset.sort.countP
            (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
              Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ y < x)) +
          (m₂.toMultiset.sort.map (monomialDiscordance e oddI x)).sum)) % 2 =
          (m₂.toMultiset.sort.countP
            (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
              Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x))) % 2 := h1
      have ih2 : (((xs.map fun x => m₂.toMultiset.sort.countP
            (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
              Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ y < x))).sum +
          (xs.map fun x => (m₂.toMultiset.sort.map (monomialDiscordance e oddI x)).sum).sum)) % 2 =
          ((xs.map fun x => m₂.toMultiset.sort.countP
            (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
              Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x))).sum) % 2 := ih
      simp only [List.map_cons, List.sum_cons]
      unfold Nat.ModEq
      omega
  have hsort1I : List.Perm (m₁.mapDomain e).toMultiset.sort (m₁.toMultiset.sort.map e) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]
    exact (Finsupp.toMultiset_map m₁ e).symm
  have hsort2I : List.Perm (m₂.mapDomain e).toMultiset.sort (m₂.toMultiset.sort.map e) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]
    exact (Finsupp.toMultiset_map m₂ e).symm
  have hcrossI : monomialCrossCount (fun a => if oddI a then (1 : ℤ) else 0)
        (m₁.mapDomain e).toMultiset.sort (m₂.mapDomain e).toMultiset.sort =
      (m₁.toMultiset.sort.map fun x => m₂.toMultiset.sort.countP
        (fun y => decide (Odd (if oddI (e x) then (1 : ℤ) else 0) ∧
          Odd (if oddI (e y) then (1 : ℤ) else 0) ∧ e y < e x))).sum := by
    unfold monomialCrossCount
    rw [(hsort1I.map _).sum_eq]
    simp only [List.map_map, Function.comp_def, hsort2I.countP_eq, List.countP_map]
  have hpar : monomialCrossCount (fun j => if oddI (e j) then (1 : ℤ) else 0)
        m₁.toMultiset.sort m₂.toMultiset.sort +
      (m₁.toMultiset.sort.map fun x =>
        (m₂.toMultiset.sort.map (monomialDiscordance e oddI x)).sum).sum ≡
    monomialCrossCount (fun a => if oddI a then (1 : ℤ) else 0)
      (m₁.mapDomain e).toMultiset.sort (m₂.mapDomain e).toMultiset.sort [MOD 2] := by
    rw [hcrossI]
    unfold monomialCrossCount
    exact houter m₁.toMultiset.sort
  have hsignJ : bulkKoszulSign (fun j => if oddI (e j) then (1 : ℤ) else 0)
        (m₁.toMultiset.sort ++ m₂.toMultiset.sort).get =
      (-1 : ℤ) ^ monomialCrossCount (fun j => if oddI (e j) then (1 : ℤ) else 0)
        m₁.toMultiset.sort m₂.toMultiset.sort := by
    have h2 : bulkKoszulSign (fun j => if oddI (e j) then (1 : ℤ) else 0)
        m₂.toMultiset.sort.get = 1 := by
      have hh := bulkKoszulSign_append_sorted (fun j => if oddI (e j) then (1 : ℤ) else 0)
        (l₁ := m₂.toMultiset.sort) (l₂ := ([] : List J)) (Multiset.pairwise_sort _ _)
      rw [List.append_nil] at hh
      have hc : monomialCrossCount (fun j => if oddI (e j) then (1 : ℤ) else 0)
          m₂.toMultiset.sort [] = 0 := by simp [monomialCrossCount]
      have hnil : bulkKoszulSign (fun j => if oddI (e j) then (1 : ℤ) else 0)
          ([] : List J).get = 1 := by simp [bulkKoszulSign]
      rwa [hc, hnil, pow_zero, one_mul] at hh
    rw [bulkKoszulSign_append_sorted _ (Multiset.pairwise_sort _ _), h2, mul_one]
  have hsignI : bulkKoszulSign (fun a => if oddI a then (1 : ℤ) else 0)
        ((m₁.mapDomain e).toMultiset.sort ++ (m₂.mapDomain e).toMultiset.sort).get =
      (-1 : ℤ) ^ monomialCrossCount (fun a => if oddI a then (1 : ℤ) else 0)
        (m₁.mapDomain e).toMultiset.sort (m₂.mapDomain e).toMultiset.sort := by
    have h2 : bulkKoszulSign (fun a => if oddI a then (1 : ℤ) else 0)
        (m₂.mapDomain e).toMultiset.sort.get = 1 := by
      have hh := bulkKoszulSign_append_sorted (fun a => if oddI a then (1 : ℤ) else 0)
        (l₁ := (m₂.mapDomain e).toMultiset.sort) (l₂ := ([] : List I)) (Multiset.pairwise_sort _ _)
      rw [List.append_nil] at hh
      have hc : monomialCrossCount (fun a => if oddI a then (1 : ℤ) else 0)
          (m₂.mapDomain e).toMultiset.sort [] = 0 := by simp [monomialCrossCount]
      have hnil : bulkKoszulSign (fun a => if oddI a then (1 : ℤ) else 0)
          ([] : List I).get = 1 := by simp [bulkKoszulSign]
      rwa [hc, hnil, pow_zero, one_mul] at hh
    rw [bulkKoszulSign_append_sorted _ (Multiset.pairwise_sort _ _), h2, mul_one]
  have hdiscSum : monomialDiscordanceSum e oddI (m₁ + m₂).toMultiset.sort =
      monomialDiscordanceSum e oddI m₁.toMultiset.sort +
      monomialDiscordanceSum e oddI m₂.toMultiset.sort +
      (m₁.toMultiset.sort.map fun x =>
        (m₂.toMultiset.sort.map (monomialDiscordance e oddI x)).sum).sum := by
    have hperm : List.Perm (m₁ + m₂).toMultiset.sort
        (m₁.toMultiset.sort ++ m₂.toMultiset.sort) := by
      apply Multiset.coe_eq_coe.mp
      rw [Multiset.sort_eq, Finsupp.toMultiset_add]
      change m₁.toMultiset + m₂.toMultiset =
        ↑(m₁.toMultiset.sort) + ↑(m₂.toMultiset.sort)
      rw [Multiset.sort_eq, Multiset.sort_eq]
    rw [monomialDiscordanceSum_perm e oddI hperm, monomialDiscordanceSum_append]
  have hexp : (monomialDiscordanceSum e oddI (m₁ + m₂).toMultiset.sort +
        monomialCrossCount (fun j => if oddI (e j) then (1 : ℤ) else 0)
          m₁.toMultiset.sort m₂.toMultiset.sort) ≡
      (monomialDiscordanceSum e oddI m₁.toMultiset.sort +
        monomialDiscordanceSum e oddI m₂.toMultiset.sort +
        monomialCrossCount (fun a => if oddI a then (1 : ℤ) else 0)
          (m₁.mapDomain e).toMultiset.sort (m₂.mapDomain e).toMultiset.sort) [MOD 2] := by
    have hpar2 : ((monomialCrossCount (fun j => if oddI (e j) then (1 : ℤ) else 0)
          m₁.toMultiset.sort m₂.toMultiset.sort +
        (m₁.toMultiset.sort.map fun x =>
          (m₂.toMultiset.sort.map (monomialDiscordance e oddI x)).sum).sum)) % 2 =
        (monomialCrossCount (fun a => if oddI a then (1 : ℤ) else 0)
          (m₁.mapDomain e).toMultiset.sort (m₂.mapDomain e).toMultiset.sort) % 2 := hpar
    unfold Nat.ModEq
    omega
  simp only [monomialEpsilonSign, hsignJ, hsignI, ← pow_add]
  exact negOnePow_eq_of_modEq hexp
