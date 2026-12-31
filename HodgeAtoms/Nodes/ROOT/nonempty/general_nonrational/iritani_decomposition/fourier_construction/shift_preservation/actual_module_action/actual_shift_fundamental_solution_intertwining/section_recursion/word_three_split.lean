module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra

public section

namespace HodgeAtoms

/-- A sum over a sorted finset is the finset sum. -/
theorem word_sum_sort {J : Type*} [LinearOrder J] (s : Finset J) (f : J → ℕ) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ i ∈ s, f i := by
  show ((s.sort (· ≤ ·)).map f).sum = (s.val.map f).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]

/-- Counting with a predicate over a sorted finset is the finset sum of the indicator. -/
theorem word_countP_sort {J : Type*} [LinearOrder J] (s : Finset J) (p : J → Prop)
    [DecidablePred p] :
    (s.sort (· ≤ ·)).countP (fun y => decide (p y)) = ∑ i ∈ s, if p i then 1 else 0 := by
  rw [List.countP_eq_length_filter, Finset.sum_boole]
  simp only [Nat.cast_id]
  rw [← Multiset.coe_card, ← Multiset.filter_coe, Finset.sort_eq, ← Finset.filter_val]
  rfl

/-- The Koszul sign of a sorted list is `1`: there are no inversions. -/
theorem word_bulkKoszulSign_of_pairwise {J : Type*} [LinearOrder J] (θ : J → ℤ) {l : List J}
    (h : l.Pairwise (· ≤ ·)) :
    bulkKoszulSign θ l.get = 1 := by
  rw [bulkKoszulSign_pow_eq]
  have hz : (∑ a : Fin l.length, ∑ b : Fin l.length,
      if a < b ∧ Odd (θ (l.get a)) ∧ Odd (θ (l.get b)) ∧ l.get b < l.get a then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hh
    · exact absurd hh.2.2.2 (not_lt.mpr (h.rel_get_of_le hh.1.le))
    · rfl
  rw [hz, pow_zero]

/-- The Koszul sign of a concatenation of two sorted lists is the cross sign. -/
theorem word_bulkKoszulSign_pair {J : Type*} [LinearOrder J] (θ : J → ℤ) {l₁ l₂ : List J}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) :
    bulkKoszulSign θ (l₁ ++ l₂).get = (-1) ^ monomialCrossCount θ l₁ l₂ := by
  rw [bulkKoszulSign_append_get, word_bulkKoszulSign_of_pairwise θ h₁,
    word_bulkKoszulSign_of_pairwise θ h₂, mul_one, one_mul]

/-- The cross count of two sorted finsets as a double finset sum. -/
theorem word_monomialCrossCount_sort {J : Type*} [LinearOrder J] (θ : J → ℤ)
    (A B : Finset J) :
    monomialCrossCount θ (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) =
      ∑ x ∈ A, ∑ y ∈ B, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0 := by
  rw [monomialCrossCount_def, word_sum_sort]
  apply Finset.sum_congr rfl
  intro x _
  rw [word_countP_sort]

/-- The cross sum over a union in the first argument splits over disjoint parts. -/
theorem word_crossSum_union_left {J : Type*} [LinearOrder J] (θ : J → ℤ)
    {A B C : Finset J} (h : Disjoint A B) :
    (∑ x ∈ A ∪ B, ∑ y ∈ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) =
      (∑ x ∈ A, ∑ y ∈ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) +
        (∑ x ∈ B, ∑ y ∈ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) :=
  Finset.sum_union h

/-- The cross sum over a union in the second argument splits over disjoint parts. -/
theorem word_crossSum_union_right {J : Type*} [LinearOrder J] (θ : J → ℤ)
    {A B C : Finset J} (h : Disjoint B C) :
    (∑ x ∈ A, ∑ y ∈ B ∪ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) =
      (∑ x ∈ A, ∑ y ∈ B, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) +
        (∑ x ∈ A, ∑ y ∈ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) := by
  calc (∑ x ∈ A, ∑ y ∈ B ∪ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0)
      = ∑ x ∈ A, ((∑ y ∈ B, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) +
          (∑ y ∈ C, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_union h
    _ = _ := Finset.sum_add_distrib

/-- The two cross sums between disjoint finsets add to the product of the odd counts. -/
theorem word_crossSum_add_swap {J : Type*} [LinearOrder J] (θ : J → ℤ)
    {A B : Finset J} (h : Disjoint A B) :
    (∑ x ∈ A, ∑ y ∈ B, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) +
        (∑ x ∈ B, ∑ y ∈ A, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) =
      (∑ x ∈ A, if Odd (θ x) then 1 else 0) * (∑ y ∈ B, if Odd (θ y) then 1 else 0) := by
  have h2 : (∑ x ∈ B, ∑ y ∈ A, if Odd (θ x) ∧ Odd (θ y) ∧ y < x then 1 else 0) =
      ∑ x ∈ A, ∑ y ∈ B, if Odd (θ x) ∧ Odd (θ y) ∧ x < y then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hc : (Odd (θ y) ∧ Odd (θ x) ∧ x < y) ↔ (Odd (θ x) ∧ Odd (θ y) ∧ x < y) := by
      constructor <;> intro hh <;> exact ⟨hh.2.1, hh.1, hh.2.2⟩
    simp only [hc]
  rw [h2, ← Finset.sum_add_distrib, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  have hne : x ≠ y := fun heq => (Finset.disjoint_left.mp h hx) (heq ▸ hy)
  by_cases hxo : Odd (θ x) <;> by_cases hyo : Odd (θ y)
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hyx : ¬ y < x := not_lt.mpr hlt.le
      simp [hxo, hyo, hlt, hyx]
    · have hxy : ¬ x < y := not_lt.mpr hlt.le
      simp [hxo, hyo, hlt, hxy]
  · simp [hxo, hyo]
  · simp [hxo, hyo]
  · simp [hxo, hyo]

/-- The elements of a sorted finset, as a function of the position, are strictly monotone. -/
theorem word_sort_get_strictMono {J : Type*} [LinearOrder J] (s : Finset J) :
    StrictMono (s.sort (· ≤ ·)).get := by
  intro a b hab
  have hle := (Finset.pairwise_sort s (· ≤ ·)).rel_get_of_le hab.le
  have hne : (s.sort (· ≤ ·)).get a ≠ (s.sort (· ≤ ·)).get b :=
    fun h => (ne_of_lt hab) ((List.Nodup.get_inj_iff (Finset.sort_nodup s (· ≤ ·))).mp h)
  exact lt_of_le_of_ne hle hne

/-- Sorting the image of a strictly monotone map is the mapped sorted list. -/
theorem word_sort_image {J K : Type*} [LinearOrder J] [LinearOrder K] {e : J → K}
    (he : StrictMono e) (s : Finset J) :
    (s.image e).sort (· ≤ ·) = (s.sort (· ≤ ·)).map e := by
  have h := StrictMonoOn.map_finsetSort (⟨e, he.injective⟩ : J ↪ K) s (he.strictMonoOn ↑s)
  have hmap : s.image e = s.map ⟨e, he.injective⟩ := by
    ext x
    simp [Finset.mem_image, Finset.mem_map]
  calc (s.image e).sort (· ≤ ·) = (s.map ⟨e, he.injective⟩).sort (· ≤ ·) := by rw [hmap]
    _ = (s.sort (· ≤ ·)).map e := h.symm

/-- The sum of the degrees of a subword over a finset of positions. -/
theorem word_subword_deg_sum {J : Type*} (w : List J) (deg : J → ℕ)
    (s : Finset (Fin w.length)) :
    (((s.sort (· ≤ ·)).map w.get).map deg).sum = ∑ i ∈ s, deg (w.get i) := by
  rw [List.map_map]
  exact word_sum_sort s (deg ∘ w.get)

/-- The subword on the image of a finset of subword positions. -/
theorem word_subword_get_map {J : Type*} [LinearOrder J] (w : List J)
    (U : Finset (Fin w.length)) (U2 : Finset (Fin ((U.sort (· ≤ ·)).map w.get).length)) :
    (U2.sort (· ≤ ·)).map ((U.sort (· ≤ ·)).map w.get).get =
      ((U2.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))).sort (· ≤ ·)).map
        w.get := by
  have he' : StrictMono (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)) :=
    fun {a b} hab => word_sort_get_strictMono U hab
  have hget : ∀ i : Fin ((U.sort (· ≤ ·)).map w.get).length,
      ((U.sort (· ≤ ·)).map w.get).get i =
        w.get ((U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)) :=
    fun i => by simp
  calc (U2.sort (· ≤ ·)).map ((U.sort (· ≤ ·)).map w.get).get
      = (U2.sort (· ≤ ·)).map
          (w.get ∘ (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))) :=
        by congr 1; funext i; exact hget i
    _ = ((U2.sort (· ≤ ·)).map
          (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))).map w.get :=
        by rw [List.map_map]
    _ = ((U2.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))).sort
          (· ≤ ·)).map w.get := by
        rw [word_sort_image he']

/-- The complement of the image of a finset of subword positions inside the position finset. -/
theorem word_image_compl_sort_get {J : Type*} [LinearOrder J] (w : List J)
    (U : Finset (Fin w.length)) (U2 : Finset (Fin ((U.sort (· ≤ ·)).map w.get).length)) :
    U2ᶜ.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)) =
      U \ U2.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)) := by
  have he' : StrictMono (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)) :=
    fun {a b} hab => word_sort_get_strictMono U hab
  have hmem : ∀ i : Fin ((U.sort (· ≤ ·)).map w.get).length,
      (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i) ∈ U :=
    fun i => (Finset.mem_sort (· ≤ ·)).mp
      (List.mem_iff_get.mpr ⟨Fin.cast (List.length_map w.get) i, rfl⟩)
  have hrange : ∀ x ∈ U, ∃ i : Fin ((U.sort (· ≤ ·)).map w.get).length,
      (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i) = x := by
    intro x hx
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
    exact ⟨⟨j.val, by rw [List.length_map]; exact j.2⟩, by exact hj⟩
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_sdiff]
    refine ⟨hmem i, ?_⟩
    intro himg
    rw [Finset.mem_image] at himg
    obtain ⟨j, hj, hje⟩ := himg
    have hji : j = i := he'.injective hje
    subst hji
    exact (Finset.mem_compl.mp hi) hj
  · intro hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨i, hi⟩ := hrange x hx.1
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_compl.mpr (fun hiU2 => hx.2 (Finset.mem_image.mpr ⟨i, hiU2, hi⟩)), hi⟩

/-- The Koszul sign of a split of a subword, as a cross sum over the original positions. -/
theorem word_bulkKoszulSign_subword {J : Type*} [LinearOrder J] (w : List J) (deg : J → ℕ)
    (U : Finset (Fin w.length)) (U2 : Finset (Fin ((U.sort (· ≤ ·)).map w.get).length)) :
    bulkKoszulSign (fun i => (deg (((U.sort (· ≤ ·)).map w.get).get i) : ℤ))
        ((U2.sort (· ≤ ·) ++ U2ᶜ.sort (· ≤ ·)).get) =
      (-1 : ℤ) ^ (∑ x ∈ U2.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)),
        ∑ y ∈ U2ᶜ.image (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i)),
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) := by
  have key : ∀ e' : Fin ((U.sort (· ≤ ·)).map w.get).length → Fin w.length,
      StrictMono e' → (∀ i, ((U.sort (· ≤ ·)).map w.get).get i = w.get (e' i)) →
      bulkKoszulSign (fun i => (deg (((U.sort (· ≤ ·)).map w.get).get i) : ℤ))
          ((U2.sort (· ≤ ·) ++ U2ᶜ.sort (· ≤ ·)).get) =
        (-1 : ℤ) ^ (∑ x ∈ U2.image e', ∑ y ∈ U2ᶜ.image e',
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) := by
    intro e' he' hget
    have hcross : monomialCrossCount (fun j => (deg (w.get j) : ℤ))
          ((U2.sort (· ≤ ·)).map e') ((U2ᶜ.sort (· ≤ ·)).map e') =
        ∑ x ∈ U2.image e', ∑ y ∈ U2ᶜ.image e',
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0 := by
      rw [monomialCrossCount_def, List.map_map,
        word_sum_sort U2 ((fun x => ((U2ᶜ.sort (· ≤ ·)).map e').countP
          (fun y => decide (Odd ((deg (w.get x) : ℤ)) ∧ Odd ((deg (w.get y) : ℤ)) ∧ y < x))) ∘ e')]
      calc (∑ i ∈ U2, ((U2ᶜ.sort (· ≤ ·)).map e').countP
            (fun y => decide (Odd ((deg (w.get (e' i)) : ℤ)) ∧
              Odd ((deg (w.get y) : ℤ)) ∧ y < e' i)))
          = ∑ i ∈ U2, ∑ j ∈ U2ᶜ,
              if Odd (deg (w.get (e' i))) ∧ Odd (deg (w.get (e' j))) ∧ e' j < e' i then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => by
              rw [List.countP_map]
              simp only [Function.comp_def]
              rw [word_countP_sort]
              exact Finset.sum_congr rfl fun j _ => by simp only [Int.odd_natCast]
        _ = ∑ x ∈ U2.image e', ∑ y ∈ U2ᶜ.image e',
              if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0 := by
            rw [Finset.sum_image (fun a _ b _ h => he'.injective h)]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_image (fun a _ b _ h => he'.injective h)]
    have hθ : (fun i => (deg (((U.sort (· ≤ ·)).map w.get).get i) : ℤ)) =
        (fun i => (fun j => (deg (w.get j) : ℤ))
          ((⟨⟨e', he'.injective⟩, fun {a b} => he'.le_iff_le⟩ :
            Fin ((U.sort (· ≤ ·)).map w.get).length ↪o Fin w.length) i)) :=
      funext fun i => congrArg (fun j => ((deg j : ℤ))) (hget i)
    rw [hθ, ← bulkKoszulSign_map_get
      (⟨⟨e', he'.injective⟩, fun {a b} => he'.le_iff_le⟩ :
        Fin ((U.sort (· ≤ ·)).map w.get).length ↪o Fin w.length)
      (fun j => (deg (w.get j) : ℤ)) ((U2.sort (· ≤ ·)) ++ (U2ᶜ.sort (· ≤ ·))), List.map_append]
    show bulkKoszulSign (fun j => (deg (w.get j) : ℤ))
        (((U2.sort (· ≤ ·)).map e') ++ ((U2ᶜ.sort (· ≤ ·)).map e')).get = _
    rw [word_bulkKoszulSign_pair _ ((Finset.pairwise_sort U2 (· ≤ ·)).map e'
        (fun a b hab => he'.monotone hab))
      ((Finset.pairwise_sort U2ᶜ (· ≤ ·)).map e' (fun a b hab => he'.monotone hab)), hcross]
  exact key (fun i => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) i))
    (fun {a b} hab => word_sort_get_strictMono U hab) (fun i => by simp)

/-- The complement of `0` together with the successors of a finset of positions. -/
theorem word_compl_insert_zero_succ_image {n : ℕ} (S : Finset (Fin n)) :
    (insert 0 (S.image Fin.succ))ᶜ = Sᶜ.image Fin.succ := by
  ext x
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · simp
  · simp [Finset.mem_image]

/-- The complement of the successors of a finset of positions. -/
theorem word_compl_succ_image {n : ℕ} (S : Finset (Fin n)) :
    (S.image Fin.succ)ᶜ = insert 0 (Sᶜ.image Fin.succ) := by
  ext x
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · simp
  · simp [Finset.mem_image]

/-- The Koszul sign when the prepended letter is on the first side. -/
theorem word_bulkKoszulSign_succ_insert {J : Type*} [LinearOrder J] (α : J) (w : List J)
    (deg : J → ℕ) (S : Finset (Fin w.length)) :
    bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
        (((insert 0 (S.image Fin.succ)).sort (· ≤ ·) ++
          ((insert 0 (S.image Fin.succ))ᶜ.sort (· ≤ ·))).get) =
      (-1 : ℤ) ^ (∑ x ∈ S, ∑ y ∈ Sᶜ,
        if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) := by
  have hget : ∀ i : Fin w.length, (α :: w).get i.succ = w.get i := fun i => by simp
  have hinj : Function.Injective (Fin.succ : Fin w.length → Fin (w.length + 1)) :=
    (show StrictMono (Fin.succ : Fin w.length → Fin (w.length + 1)) from
      fun {a b} hab => Fin.succ_lt_succ_iff.mpr hab).injective
  have hcross : (∑ x ∈ insert 0 (S.image Fin.succ), ∑ y ∈ Sᶜ.image Fin.succ,
        if Odd ((deg ((α :: w).get x) : ℤ)) ∧ Odd ((deg ((α :: w).get y) : ℤ)) ∧ y < x then 1
        else 0) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ,
        if Odd ((deg (w.get x) : ℤ)) ∧ Odd ((deg (w.get y) : ℤ)) ∧ y < x then 1 else 0 := by
    rw [Finset.sum_insert (by simp)]
    have hz : (∑ y ∈ Sᶜ.image Fin.succ,
        if Odd ((deg ((α :: w).get (0 : Fin (w.length + 1))) : ℤ)) ∧
          Odd ((deg ((α :: w).get y) : ℤ)) ∧ y < 0 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => if_neg (fun h => Fin.not_lt_zero y h.2.2)
    rw [hz, zero_add, Finset.sum_image (fun a _ b _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro j _
    rw [hget i, hget j]; simp only [Fin.succ_lt_succ_iff]
  calc bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
        (((insert 0 (S.image Fin.succ)).sort (· ≤ ·) ++
          ((insert 0 (S.image Fin.succ))ᶜ.sort (· ≤ ·))).get)
      = (-1 : ℤ) ^ monomialCrossCount (fun i => (deg ((α :: w).get i) : ℤ))
          ((insert 0 (S.image Fin.succ)).sort (· ≤ ·))
          ((insert 0 (S.image Fin.succ))ᶜ.sort (· ≤ ·)) :=
        word_bulkKoszulSign_pair _ (Finset.pairwise_sort _ (· ≤ ·))
          (Finset.pairwise_sort _ (· ≤ ·))
    _ = (-1 : ℤ) ^ (∑ x ∈ insert 0 (S.image Fin.succ),
          ∑ y ∈ (insert 0 (S.image Fin.succ))ᶜ,
          if Odd ((deg ((α :: w).get x) : ℤ)) ∧ Odd ((deg ((α :: w).get y) : ℤ)) ∧ y < x then 1
          else 0) :=
        congrArg _ (word_monomialCrossCount_sort _ _ _)
    _ = (-1 : ℤ) ^ (∑ x ∈ S, ∑ y ∈ Sᶜ,
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) := by
        rw [word_compl_insert_zero_succ_image, hcross]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        simp only [Int.odd_natCast]

/-- The Koszul sign when the prepended letter is on the second side. -/
theorem word_bulkKoszulSign_succ_image {J : Type*} [LinearOrder J] (α : J) (w : List J)
    (deg : J → ℕ) (S : Finset (Fin w.length)) :
    bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
        (((S.image Fin.succ).sort (· ≤ ·) ++ ((S.image Fin.succ)ᶜ.sort (· ≤ ·))).get) =
      (-1 : ℤ) ^ ((∑ x ∈ S, ∑ y ∈ Sᶜ,
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) +
        (if Odd (deg α) then ∑ i ∈ S, if Odd (deg (w.get i)) then 1 else 0 else 0)) := by
  have hget : ∀ i : Fin w.length, (α :: w).get i.succ = w.get i := fun i => by simp
  have h0get : (α :: w).get (0 : Fin (w.length + 1)) = α := by simp
  have hinj : Function.Injective (Fin.succ : Fin w.length → Fin (w.length + 1)) :=
    (show StrictMono (Fin.succ : Fin w.length → Fin (w.length + 1)) from
      fun {a b} hab => Fin.succ_lt_succ_iff.mpr hab).injective
  have hterm : ∀ i : Fin w.length,
      (if Odd ((deg ((α :: w).get i.succ) : ℤ)) ∧
          Odd ((deg ((α :: w).get (0 : Fin (w.length + 1))) : ℤ)) ∧
          (0 : Fin (w.length + 1)) < i.succ then 1 else 0) =
        (if Odd (deg (w.get i)) ∧ Odd (deg α) then 1 else 0) := by
    intro i
    by_cases h1 : Odd (deg (w.get i)) <;> by_cases h2 : Odd (deg α) <;>
      simp [hget i, h0get, Fin.succ_pos, Int.odd_natCast, h1, h2]
  have hinner : ∀ i : Fin w.length,
      (∑ y ∈ insert 0 (Sᶜ.image Fin.succ),
        if Odd ((deg ((α :: w).get i.succ) : ℤ)) ∧ Odd ((deg ((α :: w).get y) : ℤ)) ∧
          y < i.succ then 1 else 0) =
        (if Odd (deg (w.get i)) ∧ Odd (deg α) then 1 else 0) +
          (∑ j ∈ Sᶜ, if Odd ((deg (w.get i) : ℤ)) ∧ Odd ((deg (w.get j) : ℤ)) ∧ j < i then 1
          else 0) := by
    intro i
    rw [Finset.sum_insert (by simp), hterm i, Finset.sum_image (fun a _ b _ h => hinj h)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hget i, hget j]; simp only [Fin.succ_lt_succ_iff]
  have hcross : (∑ x ∈ S.image Fin.succ, ∑ y ∈ insert 0 (Sᶜ.image Fin.succ),
        if Odd ((deg ((α :: w).get x) : ℤ)) ∧ Odd ((deg ((α :: w).get y) : ℤ)) ∧ y < x then 1
        else 0) =
      (∑ x ∈ S, ∑ y ∈ Sᶜ,
        if Odd ((deg (w.get x) : ℤ)) ∧ Odd ((deg (w.get y) : ℤ)) ∧ y < x then 1 else 0) +
        (if Odd (deg α) then ∑ i ∈ S, if Odd (deg (w.get i)) then 1 else 0 else 0) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h),
      Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_add_distrib]
    rw [add_comm (∑ i ∈ S, if Odd (deg (w.get i)) ∧ Odd (deg α) then 1 else 0)
      (∑ x ∈ S, ∑ j ∈ Sᶜ,
        if Odd ((deg (w.get x) : ℤ)) ∧ Odd ((deg (w.get j) : ℤ)) ∧ j < x then 1 else 0)]
    congr 1
    by_cases hα : Odd (deg α)
    · rw [if_pos hα]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : Odd (deg (w.get i)) <;> simp [hα, hi]
    · rw [if_neg hα]
      apply Finset.sum_eq_zero
      intro i _
      simp [hα]
  calc bulkKoszulSign (fun i => (deg ((α :: w).get i) : ℤ))
        (((S.image Fin.succ).sort (· ≤ ·) ++ ((S.image Fin.succ)ᶜ.sort (· ≤ ·))).get)
      = (-1 : ℤ) ^ monomialCrossCount (fun i => (deg ((α :: w).get i) : ℤ))
          ((S.image Fin.succ).sort (· ≤ ·)) ((S.image Fin.succ)ᶜ.sort (· ≤ ·)) :=
        word_bulkKoszulSign_pair _ (Finset.pairwise_sort _ (· ≤ ·))
          (Finset.pairwise_sort _ (· ≤ ·))
    _ = (-1 : ℤ) ^ (∑ x ∈ S.image Fin.succ, ∑ y ∈ (S.image Fin.succ)ᶜ,
          if Odd ((deg ((α :: w).get x) : ℤ)) ∧ Odd ((deg ((α :: w).get y) : ℤ)) ∧ y < x then 1
          else 0) :=
        congrArg _ (word_monomialCrossCount_sort _ _ _)
    _ = (-1 : ℤ) ^ ((∑ x ∈ S, ∑ y ∈ Sᶜ,
          if Odd (deg (w.get x)) ∧ Odd (deg (w.get y)) ∧ y < x then 1 else 0) +
        (if Odd (deg α) then ∑ i ∈ S, if Odd (deg (w.get i)) then 1 else 0 else 0)) := by
        rw [word_compl_succ_image, hcross]
        congr 2
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        simp only [Int.odd_natCast]

/-- Splittings of a word into three parts, with the first part given: reindexing by the
colouring of the positions. -/
theorem word_threePart_sum_left {J : Type*} [LinearOrder J] (w : List J)
    {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin w.length) → Finset (Fin w.length) → Finset (Fin w.length) → M) :
    (∑ c : Fin w.length → Fin 3,
      F (Finset.univ.filter fun i => c i = 0) (Finset.univ.filter fun i => c i = 1)
        (Finset.univ.filter fun i => c i = 2)) =
    ∑ U : Finset (Fin w.length), ∑ V : Finset (Fin (((Uᶜ.sort (· ≤ ·)).map w.get).length)),
      F U (V.image (fun j => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
        (Uᶜ \ V.image (fun j => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j))) := by
  have htri : ∀ (c : Fin w.length → Fin 3) (i : Fin w.length), c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    intro c i
    have h2 := (c i).2
    have h : (c i).val = 0 ∨ (c i).val = 1 ∨ (c i).val = 2 := by omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hrange : ∀ (s : Finset (Fin w.length)) (x : Fin w.length), x ∈ s →
      ∃ j : Fin ((s.sort (· ≤ ·)).map w.get).length,
        (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) = x := by
    intro s x hx
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
    exact ⟨⟨j.val, by rw [List.length_map]; exact j.2⟩, by exact hj⟩
  have hmem : ∀ (s : Finset (Fin w.length)) (j : Fin ((s.sort (· ≤ ·)).map w.get).length),
      (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ s :=
    fun s j => (Finset.mem_sort (· ≤ ·)).mp
      (List.mem_iff_get.mpr ⟨Fin.cast (List.length_map w.get) j, rfl⟩)
  have hinj : ∀ s : Finset (Fin w.length), Function.Injective
      (fun j : Fin ((s.sort (· ≤ ·)).map w.get).length =>
        (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) :=
    fun s => (show StrictMono (fun j : Fin ((s.sort (· ≤ ·)).map w.get).length =>
        (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) from
      fun {a b} hab => word_sort_get_strictMono s hab).injective
  let e : (Fin w.length → Fin 3) ≃
      (Σ U : Finset (Fin w.length), Finset (Fin (((Uᶜ.sort (· ≤ ·)).map w.get).length))) :=
    { toFun := fun c => ⟨Finset.univ.filter (fun i => c i = 0),
        Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)⟩
      invFun := fun x i => if i ∈ x.1 then 0 else if i ∈ x.2.image
          (fun j => (x.1ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) then 1 else 2
      left_inv := by
        intro c
        funext i
        show (if i ∈ Finset.univ.filter (fun i => c i = 0) then (0 : Fin 3)
          else if i ∈ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
            (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
              (Fin.cast (List.length_map w.get) j)) then 1 else 2) = c i
        rcases htri c i with h0 | h1 | h2
        · rw [if_pos (by simp [h0]), h0]
        · have hi0 : i ∉ Finset.univ.filter (fun i => c i = 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]; decide
          obtain ⟨j, hj⟩ := hrange _ i (Finset.mem_compl.mpr hi0)
          have hjV : j ∈ Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hj]; exact h1
          rw [if_neg hi0, if_pos (Finset.mem_image.mpr ⟨j, hjV, hj⟩), h1]
        · have hi0 : i ∉ Finset.univ.filter (fun i => c i = 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2]; decide
          have himg : i ∉ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
              (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) := by
            intro hmemimg
            rw [Finset.mem_image] at hmemimg
            obtain ⟨j, hjV, hj⟩ := hmemimg
            have hc1 : c i = 1 := by
              rw [← hj]
              exact (Finset.mem_filter.mp hjV).2
            rw [h2] at hc1
            exact (by decide : ¬ ((2 : Fin 3) = 1)) hc1
          rw [if_neg hi0, if_neg himg, h2]
      right_inv := by
        intro x
        obtain ⟨U, V⟩ := x
        have hU : Finset.univ.filter (fun i => (if i ∈ U then (0 : Fin 3)
            else if i ∈ V.image (fun j => (Uᶜ.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) then 1 else 2) = 0) = U := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          show ((if i ∈ U then (0 : Fin 3)
            else if i ∈ V.image (fun j => (Uᶜ.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) then 1 else 2) = 0) ↔ i ∈ U
          by_cases hiU : i ∈ U
          · rw [if_pos hiU]; simp [hiU]
          · by_cases himg : i ∈ V.image (fun j => (Uᶜ.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j))
            · rw [if_neg hiU, if_pos himg]; simp [hiU]
            · rw [if_neg hiU, if_neg himg]; simp [hiU]
        refine Sigma.ext hU ?_
        dsimp only
        rw [hU]
        apply heq_of_eq
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show ((if (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ U then (0 : Fin 3)
          else if (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ V.image
              (fun j => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) then 1
            else 2) = 1) ↔ j ∈ V
        have hnotU : (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∉ U :=
          Finset.mem_compl.mp (hmem Uᶜ j)
        rw [if_neg hnotU]
        by_cases hjV : j ∈ V
        · rw [if_pos (Finset.mem_image.mpr ⟨j, hjV, rfl⟩)]; simp [hjV]
        · rw [if_neg (by
            intro hmemimg
            rw [Finset.mem_image] at hmemimg
            obtain ⟨a, haV, haj⟩ := hmemimg
            exact hjV ((hinj Uᶜ haj) ▸ haV))]
          simp [hjV] }
  calc (∑ c : Fin w.length → Fin 3,
        F (Finset.univ.filter fun i => c i = 0) (Finset.univ.filter fun i => c i = 1)
          (Finset.univ.filter fun i => c i = 2))
      = ∑ x : (Σ U : Finset (Fin w.length),
            Finset (Fin (((Uᶜ.sort (· ≤ ·)).map w.get).length))),
          F x.1 (x.2.image (fun j => (x.1ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
            (x.1ᶜ \ x.2.image
              (fun j => (x.1ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j))) :=
        Fintype.sum_equiv e _ _ (by
          intro c
          have himg1 : (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
              (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) =
              Finset.univ.filter (fun i => c i = 1) := by
            ext i
            constructor
            · intro hi
              rw [Finset.mem_image] at hi
              obtain ⟨j, hjV, hj⟩ := hi
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ i, ?_⟩
              rw [← hj]
              exact (Finset.mem_filter.mp hjV).2
            · intro hi
              have h1 : c i = 1 := (Finset.mem_filter.mp hi).2
              have hi0 : i ∉ Finset.univ.filter (fun i => c i = 0) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]; decide
              obtain ⟨j, hj⟩ := hrange _ i (Finset.mem_compl.mpr hi0)
              rw [Finset.mem_image]
              exact ⟨j, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hj]; exact h1, hj⟩
          have hf2 : (Finset.univ.filter (fun i => c i = 0))ᶜ \
                (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
                  (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
                    (Fin.cast (List.length_map w.get) j)) =
              Finset.univ.filter (fun i => c i = 2) := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
              true_and]
            have himg1i : i ∈ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
                (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
                  (Fin.cast (List.length_map w.get) j)) ↔ c i = 1 := by
              rw [himg1]
              simp [Finset.mem_filter]
            rw [himg1i]
            rcases htri c i with h | h | h <;> rw [h] <;> decide
          show F (Finset.univ.filter fun i => c i = 0) (Finset.univ.filter fun i => c i = 1)
              (Finset.univ.filter fun i => c i = 2) =
            F (Finset.univ.filter fun i => c i = 0)
              ((Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
                (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
                  (Fin.cast (List.length_map w.get) j)))
              ((Finset.univ.filter (fun i => c i = 0))ᶜ \
                (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 1)).image
                  (fun j => ((Finset.univ.filter (fun i => c i = 0))ᶜ.sort (· ≤ ·)).get
                    (Fin.cast (List.length_map w.get) j)))
          rw [hf2, himg1])
    _ = ∑ U : Finset (Fin w.length), ∑ V : Finset (Fin (((Uᶜ.sort (· ≤ ·)).map w.get).length)),
          F U (V.image (fun j => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
            (Uᶜ \ V.image (fun j => (Uᶜ.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j))) :=
        Fintype.sum_sigma _

/-- Splittings of a word into three parts, with the third part given: reindexing by the
colouring of the positions. -/
theorem word_threePart_sum_right {J : Type*} [LinearOrder J] (w : List J)
    {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin w.length) → Finset (Fin w.length) → Finset (Fin w.length) → M) :
    (∑ c : Fin w.length → Fin 3,
      F (Finset.univ.filter fun i => c i = 0) (Finset.univ.filter fun i => c i = 1)
        (Finset.univ.filter fun i => c i = 2)) =
    ∑ U : Finset (Fin w.length), ∑ V : Finset (Fin (((U.sort (· ≤ ·)).map w.get).length)),
      F (V.image (fun j => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
        (U \ V.image (fun j => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
        Uᶜ := by
  have htri : ∀ (c : Fin w.length → Fin 3) (i : Fin w.length), c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    intro c i
    have h2 := (c i).2
    have h : (c i).val = 0 ∨ (c i).val = 1 ∨ (c i).val = 2 := by omega
    rcases h with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hrange : ∀ (s : Finset (Fin w.length)) (x : Fin w.length), x ∈ s →
      ∃ j : Fin ((s.sort (· ≤ ·)).map w.get).length,
        (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) = x := by
    intro s x hx
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
    exact ⟨⟨j.val, by rw [List.length_map]; exact j.2⟩, by exact hj⟩
  have hmem : ∀ (s : Finset (Fin w.length)) (j : Fin ((s.sort (· ≤ ·)).map w.get).length),
      (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ s :=
    fun s j => (Finset.mem_sort (· ≤ ·)).mp
      (List.mem_iff_get.mpr ⟨Fin.cast (List.length_map w.get) j, rfl⟩)
  have hinj : ∀ s : Finset (Fin w.length), Function.Injective
      (fun j : Fin ((s.sort (· ≤ ·)).map w.get).length =>
        (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) :=
    fun s => (show StrictMono (fun j : Fin ((s.sort (· ≤ ·)).map w.get).length =>
        (s.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) from
      fun {a b} hab => word_sort_get_strictMono s hab).injective
  let e : (Fin w.length → Fin 3) ≃
      (Σ U : Finset (Fin w.length), Finset (Fin (((U.sort (· ≤ ·)).map w.get).length))) :=
    { toFun := fun c => ⟨Finset.univ.filter (fun i => c i ≠ 2),
        Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)⟩
      invFun := fun x i => if i ∈ x.2.image
          (fun j => (x.1.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) then 0
        else if i ∈ x.1 then 1 else 2
      left_inv := by
        intro c
        funext i
        show (if i ∈ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
            (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
              (Fin.cast (List.length_map w.get) j)) then (0 : Fin 3)
          else if i ∈ Finset.univ.filter (fun i => c i ≠ 2) then 1 else 2) = c i
        rcases htri c i with h0 | h1 | h2
        · have hiU : i ∈ Finset.univ.filter (fun i => c i ≠ 2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0]; decide
          obtain ⟨j, hj⟩ := hrange _ i hiU
          have hjV : j ∈ Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hj]; exact h0
          rw [if_pos (Finset.mem_image.mpr ⟨j, hjV, hj⟩), h0]
        · have himg : i ∉ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
              (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) := by
            intro hmemimg
            rw [Finset.mem_image] at hmemimg
            obtain ⟨j, hjV, hj⟩ := hmemimg
            have hc0 : c i = 0 := by
              rw [← hj]
              exact (Finset.mem_filter.mp hjV).2
            rw [h1] at hc0
            exact (by decide : ¬ ((1 : Fin 3) = 0)) hc0
          have hiU : i ∈ Finset.univ.filter (fun i => c i ≠ 2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1]; decide
          rw [if_neg himg, if_pos hiU, h1]
        · have himg : i ∉ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
              (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) := by
            intro hmemimg
            rw [Finset.mem_image] at hmemimg
            obtain ⟨j, hjV, hj⟩ := hmemimg
            have hc0 : c i = 0 := by
              rw [← hj]
              exact (Finset.mem_filter.mp hjV).2
            rw [h2] at hc0
            exact (by decide : ¬ ((2 : Fin 3) = 0)) hc0
          have hiU : i ∉ Finset.univ.filter (fun i => c i ≠ 2) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2]; decide
          rw [if_neg himg, if_neg hiU, h2]
      right_inv := by
        intro x
        obtain ⟨U, V⟩ := x
        have hU : Finset.univ.filter (fun i => (if i ∈ V.image
            (fun j => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) then (0 : Fin 3)
            else if i ∈ U then 1 else 2) ≠ 2) = U := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          show ((if i ∈ V.image (fun j => (U.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) then (0 : Fin 3)
              else if i ∈ U then 1 else 2) ≠ 2) ↔ i ∈ U
          by_cases hiU : i ∈ U
          · by_cases himg : i ∈ V.image (fun j => (U.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j))
            · rw [if_pos himg]; simp [hiU]
            · rw [if_neg himg, if_pos hiU]; simp [hiU]
          · have himg : i ∉ V.image (fun j => (U.sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) := by
              intro hmemimg
              rw [Finset.mem_image] at hmemimg
              obtain ⟨a, -, ha⟩ := hmemimg
              exact hiU (ha ▸ hmem U a)
            rw [if_neg himg, if_neg hiU]; simp [hiU]
        refine Sigma.ext hU ?_
        dsimp only
        rw [hU]
        apply heq_of_eq
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show ((if (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ V.image
              (fun j => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) then (0 : Fin 3)
            else if (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ U then 1
            else 2) = 0) ↔ j ∈ V
        have hmemU : (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j) ∈ U := hmem U j
        by_cases hjV : j ∈ V
        · rw [if_pos (Finset.mem_image.mpr ⟨j, hjV, rfl⟩)]; simp [hjV]
        · rw [if_neg (by
            intro hmemimg
            rw [Finset.mem_image] at hmemimg
            obtain ⟨a, haV, haj⟩ := hmemimg
            exact hjV ((hinj U haj) ▸ haV)), if_pos hmemU]
          simp [hjV]
        }
  calc (∑ c : Fin w.length → Fin 3,
        F (Finset.univ.filter fun i => c i = 0) (Finset.univ.filter fun i => c i = 1)
          (Finset.univ.filter fun i => c i = 2))
      = ∑ x : (Σ U : Finset (Fin w.length),
            Finset (Fin (((U.sort (· ≤ ·)).map w.get).length))),
          F (x.2.image (fun j => (x.1.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
            (x.1 \ x.2.image (fun j => (x.1.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
            x.1ᶜ :=
        Fintype.sum_equiv e _ _ (by
          intro c
          have himg0 : (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
              (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                (Fin.cast (List.length_map w.get) j)) =
              Finset.univ.filter (fun i => c i = 0) := by
            ext i
            constructor
            · intro hi
              rw [Finset.mem_image] at hi
              obtain ⟨j, hjV, hj⟩ := hi
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ i, ?_⟩
              rw [← hj]
              exact (Finset.mem_filter.mp hjV).2
            · intro hi
              have h0 : c i = 0 := (Finset.mem_filter.mp hi).2
              have hiU : i ∈ Finset.univ.filter (fun i => c i ≠ 2) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0]; decide
              obtain ⟨j, hj⟩ := hrange _ i hiU
              rw [Finset.mem_image]
              exact ⟨j, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hj]; exact h0, hj⟩
          have hf1 : (Finset.univ.filter (fun i => c i ≠ 2)) \
                (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
                  (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                    (Fin.cast (List.length_map w.get) j)) =
              Finset.univ.filter (fun i => c i = 1) := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            have himg0i : i ∈ (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
                (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                  (Fin.cast (List.length_map w.get) j)) ↔ c i = 0 := by
              rw [himg0]
              simp [Finset.mem_filter]
            rw [himg0i]
            rcases htri c i with h | h | h <;> rw [h] <;> decide
          have hf2 : (Finset.univ.filter (fun i => c i ≠ 2))ᶜ =
              Finset.univ.filter (fun i => c i = 2) := by
            ext i
            simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          show F (Finset.univ.filter fun i => c i = 0) (Finset.univ.filter fun i => c i = 1)
              (Finset.univ.filter fun i => c i = 2) =
            F ((Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
                (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                  (Fin.cast (List.length_map w.get) j)))
              ((Finset.univ.filter (fun i => c i ≠ 2)) \
                (Finset.univ.filter (fun j => c (((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)) = 0)).image
                  (fun j => ((Finset.univ.filter (fun i => c i ≠ 2)).sort (· ≤ ·)).get
                    (Fin.cast (List.length_map w.get) j)))
              (Finset.univ.filter (fun i => c i ≠ 2))ᶜ
          rw [hf1, hf2, himg0])
    _ = ∑ U : Finset (Fin w.length), ∑ V : Finset (Fin (((U.sort (· ≤ ·)).map w.get).length)),
          F (V.image (fun j => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
            (U \ V.image (fun j => (U.sort (· ≤ ·)).get (Fin.cast (List.length_map w.get) j)))
            Uᶜ :=
        Fintype.sum_sigma _

end HodgeAtoms
