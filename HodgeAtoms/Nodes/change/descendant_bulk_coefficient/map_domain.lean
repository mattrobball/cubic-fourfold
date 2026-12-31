module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.descendant_list_helpers.api

public section

namespace HodgeAtoms

/-- The descendant bulk coefficient commutes with a strictly monotone reindexing of the
index type: `Finsupp.mapDomain ι v` has the same bulk coefficient, evaluated on mapped
words, as `v` with the pulled-back parity. -/
theorem descendantBulkCoefficient_mapDomain_strictMono
    {L J R : Type*} [LinearOrder L] [LinearOrder J]
    [AddCommGroup R] [Module ℚ R]
    (ι : L → J) (hι : StrictMono ι)
    (oddJ : J → Bool) (v : L →₀ ℕ) (eval : List J → R) :
    descendantBulkCoefficient oddJ (Finsupp.mapDomain ι v) eval =
      descendantBulkCoefficient (oddJ ∘ ι) v (fun w => eval (w.map ι)) := by
  classical
  have hinj : Function.Injective ι := hι.injective
  have hoddInv : ∀ w : List L, descendantOddInv oddJ (w.map ι) = descendantOddInv (oddJ ∘ ι) w := by
    intro w
    induction w with
    | nil => simp [descendantOddInv_nil]
    | cons x xs ih =>
      simp only [descendantOddInv_cons, List.map_cons] at ih ⊢
      congr 1
      cases h : oddJ (ι x)
      · simp [h]
      · simp [h, List.countP_map, Function.comp_def, hι.lt_iff_lt]
  let u : J →₀ ℕ := Finsupp.mapDomain ι v
  have hmult : u.toMultiset = v.toMultiset.map ι := (Finsupp.toMultiset_map v ι).symm
  have hperm : List.Perm u.toMultiset.toList (v.toMultiset.toList.map ι) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hmult]
    have hv : ((v.toMultiset.toList.map ι : List J) : Multiset J) =
        (v.toMultiset.toList : Multiset L).map ι := rfl
    rw [hv, Multiset.coe_toList]
  have hu_apply : ∀ l : L, u (ι l) = v l := by
    intro l
    dsimp only [u]
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hl : l ∈ v.support
    · rw [Finset.sum_eq_single l]
      · simp
      · intro a _ hne
        exact Finsupp.single_eq_of_ne (fun h => hne (hinj h.symm))
      · intro h; exact (h hl).elim
    · rw [Finsupp.notMem_support_iff.mp hl]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ l := fun h => hl (h ▸ ha)
      exact Finsupp.single_eq_of_ne (fun h => hne (hinj h.symm))
  have hlen : u.toMultiset.toList.length = v.toMultiset.toList.length :=
    hperm.length_eq.trans (List.length_map ..)
  have hoddCnt : u.toMultiset.toList.countP oddJ = v.toMultiset.toList.countP (oddJ ∘ ι) := by
    rw [hperm.countP_eq, List.countP_map]
  have hforb : (∃ j ∈ u.support, oddJ j = true ∧ 1 < u j) ↔
      (∃ l ∈ v.support, (oddJ ∘ ι) l = true ∧ 1 < v l) := by
    constructor
    · rintro ⟨j, hj, hodd, hgt⟩
      have hne : u j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hjr : j ∈ Set.range ι := by
        by_contra hnr
        exact hne (Finsupp.mapDomain_of_notMem_range v j hnr)
      obtain ⟨l, rfl⟩ := hjr
      rw [hu_apply l] at hgt hne
      exact ⟨l, Finsupp.mem_support_iff.mpr hne, hodd, hgt⟩
    · rintro ⟨l, hl, hodd, hgt⟩
      have hne : v l ≠ 0 := Finsupp.mem_support_iff.mp hl
      refine ⟨ι l, Finsupp.mem_support_iff.mpr ?_, hodd, ?_⟩
      · rwa [hu_apply l]
      · rwa [hu_apply l]
  have hbridgeL : ∀ (o : L → Bool) (w : List L),
      (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if o i then rest.countP (fun j => o j && decide (j < i)) else 0).sum =
        descendantOddInv o w := by
    intro o w
    induction w with
    | nil => simp [List.tails, descendantOddInv_nil]
    | cons a as ih =>
      rw [descendantOddInv_cons]
      simp [List.tails, ih]
  have hbridgeJ : ∀ (o : J → Bool) (w : List J),
      (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if o i then rest.countP (fun j => o j && decide (j < i)) else 0).sum =
        descendantOddInv o w := by
    intro o w
    induction w with
    | nil => simp [List.tails, descendantOddInv_nil]
    | cons a as ih =>
      rw [descendantOddInv_cons]
      simp [List.tails, ih]
  unfold descendantBulkCoefficient
  dsimp only
  change (if ∃ j ∈ u.support, oddJ j = true ∧ 1 < u j then 0 else
    ((u.toMultiset.toList.length.factorial : ℚ)⁻¹) •
      ∑ word ∈ u.toMultiset.toList.permutations.toFinset,
        (-1 : ℚ) ^ (u.toMultiset.toList.countP oddJ *
          (u.toMultiset.toList.countP oddJ - 1) / 2 + (word.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddJ i then rest.countP (fun j => oddJ j && decide (j < i)) else 0).sum) • eval word) =
    if ∃ l ∈ v.support, (oddJ ∘ ι) l = true ∧ 1 < v l then 0 else
      ((v.toMultiset.toList.length.factorial : ℚ)⁻¹) •
        ∑ word ∈ v.toMultiset.toList.permutations.toFinset,
          (-1 : ℚ) ^ (v.toMultiset.toList.countP (oddJ ∘ ι) *
            (v.toMultiset.toList.countP (oddJ ∘ ι) - 1) / 2 + (word.tails.map fun tail => match tail with | [] => 0 | i :: rest => if (oddJ ∘ ι) i then rest.countP (fun j => (oddJ ∘ ι) j && decide (j < i)) else 0).sum) •
            eval (word.map ι)
  by_cases hf : ∃ l ∈ v.support, (oddJ ∘ ι) l = true ∧ 1 < v l
  · rw [ite_eq_left_iff.mpr (fun h => (h (hforb.mpr hf)).elim),
        ite_eq_left_iff.mpr (fun h => (h hf).elim)]
  · rw [ite_eq_right_iff.mpr (fun h => (hf (hforb.mp h)).elim),
        ite_eq_right_iff.mpr (fun h => (hf h).elim), hlen, hoddCnt]
    congr 1
    symm
    refine Finset.sum_bij (fun w _ => w.map ι) ?_ ?_ ?_ ?_
    · intro w hw
      rw [List.mem_toFinset, List.mem_permutations] at hw ⊢
      exact (hw.map ι).trans hperm.symm
    · intro w₁ _ w₂ _ heq
      exact List.map_injective_iff.mpr hinj heq
    · intro w' hw'
      rw [List.mem_toFinset, List.mem_permutations] at hw'
      have hw'm : List.Perm w' (v.toMultiset.toList.map ι) := hw'.trans hperm
      have hsub : ∀ j ∈ w', ∃ l, ι l = j := by
        intro j hj
        have hj' := hw'm.subset hj
        rw [List.mem_map] at hj'
        obtain ⟨l, _, rfl⟩ := hj'
        exact ⟨l, rfl⟩
      have hex : ∃ w : List L, w.map ι = w' := by
        clear hw' hw'm
        induction w' with
        | nil => exact ⟨[], rfl⟩
        | cons j js ih =>
          obtain ⟨l, rfl⟩ := hsub j (List.mem_cons_self ..)
          obtain ⟨ws, hws⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          exact ⟨l :: ws, by simp [hws]⟩
      obtain ⟨w, hwmap⟩ := hex
      refine ⟨w, ?_, hwmap⟩
      rw [List.mem_toFinset, List.mem_permutations, List.perm_iff_count]
      intro l
      have hc := (List.perm_iff_count.mp (hwmap ▸ hw'm)) (ι l)
      rwa [List.count_map_of_injective w ι hinj l,
        List.count_map_of_injective v.toMultiset.toList ι hinj l] at hc
    · intro w _
      rw [hbridgeJ oddJ (w.map ι), hbridgeL (oddJ ∘ ι) w, hoddInv w]

end HodgeAtoms
