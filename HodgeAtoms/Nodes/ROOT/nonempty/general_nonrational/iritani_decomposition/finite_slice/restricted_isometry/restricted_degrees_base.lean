module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open scoped BigOperators Classical

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

theorem mbOf_bidegree {K : Type*} [Fintype K] {dτ : {a : ℕ // 0 < a} → ℕ}
    {columnDegree : K → ℕ} {τIndex : K ↪ {a : ℕ // 0 < a}}
    (hdτ : ∀ i, dτ (τIndex i) = columnDegree i) (n : K →₀ ℕ)
    (hbound : ∀ j, Odd (columnDegree j) → n j ≤ 1) :
    (CountableSuperPolynomialAlgebra.monomialBidegree dτ
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)))).1 =
        n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) ∧
      (((Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))).card : ZMod 2) =
        n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) := by
  classical
  have heven : ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j))).sum
        (fun a m => (m : ℤ) * (2 - (dτ a.1 : ℤ))) =
      ∑ j ∈ n.support, if Even (columnDegree j) then
        ((n j : ℤ) * (2 - (columnDegree j : ℤ))) else 0 := by
    simp only [Finsupp.sum, Finsupp.support_subtypeDomain, Finsupp.subtypeDomain_apply]
    rw [Finset.sum_subtype_eq_sum_filter
      (fun x => (↑((Finsupp.mapDomain τIndex n) x) : ℤ) * (2 - (dτ x : ℤ)))]
    rw [Finset.sum_filter, Finsupp.support_mapDomain_embedding, Finset.sum_map]
    simp only [Finsupp.mapDomain_apply_of_injective τIndex.injective, hdτ]
  have hodd : ((Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))).sum
        (fun a => 2 - (dτ a.1 : ℤ)) =
      ∑ j ∈ n.support, if Odd (columnDegree j) then
        ((n j : ℤ) * (2 - (columnDegree j : ℤ))) else 0 := by
    have hA : ((Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))).sum
          (fun a => 2 - (dτ a.1 : ℤ)) =
        ∑ j ∈ n.support, if Odd (columnDegree j) then
          (2 - (columnDegree j : ℤ)) else 0 := by
      rw [Finset.sum_subtype_eq_sum_filter (fun x => 2 - (dτ x : ℤ)),
        Finset.sum_filter, Finsupp.support_mapDomain_embedding,
        Finset.sum_map]
      simp only [hdτ]
    rw [hA]
    refine Finset.sum_congr rfl fun j hjsup => ?_
    by_cases hO : Odd (columnDegree j)
    · rw [if_pos hO, if_pos hO]
      have hle := hbound j hO
      have hne : n j ≠ 0 := Finsupp.mem_support_iff.mp hjsup
      have hnj : n j = 1 := by omega
      rw [hnj, Nat.cast_one, one_mul]
    · rw [if_neg hO, if_neg hO]
  have hcard : (((Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))).card : ZMod 2) =
      ((n.support.filter (fun j => Odd (columnDegree j))).card : ZMod 2) := by
    have h1 : ((Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))).card =
        ((n.support.map τIndex).filter (fun a => Odd (dτ a))).card := by
      rw [Finset.card_subtype, Finsupp.support_mapDomain_embedding]
    have h2 : ((n.support.map τIndex).filter (fun a => Odd (dτ a))) =
        (n.support.filter (fun j => Odd (dτ (⇑τIndex j)))).map τIndex := by
      rw [Finset.filter_map]
      congr 1
    rw [h1, h2, Finset.card_map]
    exact congrArg (fun s => (s.card : ZMod 2))
      (Finset.filter_congr (p := fun j => Odd (dτ (⇑τIndex j)))
        (q := fun j => Odd (columnDegree j)) fun j _ => by rw [hdτ j])
  refine ⟨?_, ?_⟩
  · rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
    dsimp only
    rw [heven, hodd, ← Finset.sum_add_distrib]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hE : Even (columnDegree j)
    · have hO : ¬ Odd (columnDegree j) := Nat.not_odd_iff_even.mpr hE
      rw [if_pos hE, if_neg hO, add_zero]
    · have hO : Odd (columnDegree j) := Nat.not_even_iff_odd.mp hE
      rw [if_neg hE, if_pos hO, zero_add]
  · rw [hcard]
    have hsum2 : n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
        ∑ j ∈ n.support.filter (fun j => Odd (columnDegree j)), (1 : ZMod 2) := by
      simp only [Finsupp.sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hjsup => ?_
      by_cases hO : Odd (columnDegree j)
      · rw [if_pos hO]
        have hle := hbound j hO
        have hne : n j ≠ 0 := Finsupp.mem_support_iff.mp hjsup
        have hnj : n j = 1 := by omega
        have h1 : ((columnDegree j : ℕ) : ZMod 2) = 1 := by
          have h1one : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := (Nat.cast_one).symm
          obtain ⟨t, ht⟩ := hO
          rw [ht, h1one, ZMod.natCast_eq_natCast_iff']
          omega
        rw [hnj, Nat.cast_one, one_mul, h1]
      · rw [if_neg hO]
        have he : Even (columnDegree j) := Nat.not_odd_iff_even.mp hO
        have h0 : ((columnDegree j : ℕ) : ZMod 2) = 0 := by
          have h0zero : (0 : ZMod 2) = ((0 : ℕ) : ZMod 2) := (Nat.cast_zero).symm
          obtain ⟨t, ht⟩ := he
          rw [ht, h0zero, ZMod.natCast_eq_natCast_iff']
          omega
        rw [h0, mul_zero]
    rw [hsum2, Finset.sum_const]
    simp

theorem bulkIndex_reconstruction {K : Type*} [Fintype K]
    {dτ : {a : ℕ // 0 < a} → ℕ} {columnDegree : K → ℕ}
    {τIndex : K ↪ {a : ℕ // 0 < a}}
    (hdτ : ∀ i, dτ (τIndex i) = columnDegree i)
    (mb : (({a : {n : ℕ // 0 < n} // Even (dτ a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (dτ a)}))
    (hsupp : (∀ a0 ∈ mb.1.support, a0.val ∈ Finset.univ.map τIndex) ∧
      (∀ a0 ∈ mb.2, a0.val ∈ Finset.univ.map τIndex)) :
    ∃ n : K →₀ ℕ,
      (∀ j, Odd (columnDegree j) → n j ≤ 1) ∧
      mb = ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) := by
  classical
  let n : K →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j =>
    if h : Even (columnDegree j) then
      mb.1 ⟨τIndex j, by rw [hdτ j]; exact h⟩
    else if h' : Odd (columnDegree j) then
      if ⟨τIndex j, by rw [hdτ j]; exact h'⟩ ∈ mb.2 then 1 else 0
    else 0
  have hnbound : ∀ j, Odd (columnDegree j) → n j ≤ 1 := by
    intro j hj
    change (if h : Even (columnDegree j) then
        mb.1 ⟨τIndex j, by rw [hdτ j]; exact h⟩
      else if h' : Odd (columnDegree j) then
        if ⟨τIndex j, by rw [hdτ j]; exact h'⟩ ∈ mb.2 then 1 else 0 else 0) ≤ 1
    rw [dif_neg (Nat.not_even_iff_odd.mpr hj), dif_pos hj]
    split_ifs <;> simp
  have h1 : mb.1 = (Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)) := by
    ext a0
    rw [Finsupp.subtypeDomain_apply]
    by_cases ha0 : a0 ∈ mb.1.support
    · obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (hsupp.1 a0 ha0)
      rw [← hj, Finsupp.mapDomain_apply_of_injective τIndex.injective]
      have hE : Even (columnDegree j) := by
        have h := a0.2; rw [← hj] at h; rw [hdτ j] at h; exact h
      show mb.1 a0 = if h : Even (columnDegree j) then
        mb.1 ⟨τIndex j, by rw [hdτ j]; exact h⟩ else _
      rw [dif_pos hE]
      exact congrArg mb.1 (Subtype.ext hj.symm)
    · have h0 : mb.1 a0 = 0 := Finsupp.notMem_support_iff.mp ha0
      rw [h0]
      by_cases hr : ∃ j, τIndex j = a0.1
      · obtain ⟨j, hj⟩ := hr
        rw [← hj, Finsupp.mapDomain_apply_of_injective τIndex.injective]
        have hE : Even (columnDegree j) := by
          have h := a0.2; rw [← hj] at h; rw [hdτ j] at h; exact h
        show (0 : ℕ) = if h : Even (columnDegree j) then
          mb.1 ⟨τIndex j, by rw [hdτ j]; exact h⟩ else _
        rw [dif_pos hE]
        exact h0.symm.trans (congrArg mb.1 (Subtype.ext hj.symm))
      · exact (Finsupp.mapDomain_of_notMem_range _ _
          fun h => hr (Set.mem_range.mp h)).symm
  have h2m : mb.2 =
      (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j)) := by
    ext a0
    simp only [Finset.mem_subtype, Finsupp.support_mapDomain_embedding, Finset.mem_map,
      Finsupp.mem_support_iff]
    by_cases hr : ∃ j, τIndex j = a0.1
    · obtain ⟨j, hj⟩ := hr
      have hO : Odd (columnDegree j) := by
        have h := a0.2; rw [← hj] at h; rw [hdτ j] at h; exact h
      have hnj : n j = if ⟨τIndex j, by rw [hdτ j]; exact hO⟩ ∈ mb.2 then 1 else 0 := by
        show (if h : Even (columnDegree j) then
            mb.1 ⟨τIndex j, by rw [hdτ j]; exact h⟩
          else if h' : Odd (columnDegree j) then
            if ⟨τIndex j, by rw [hdτ j]; exact h'⟩ ∈ mb.2 then 1 else 0 else 0) =
              if ⟨τIndex j, by rw [hdτ j]; exact hO⟩ ∈ mb.2 then 1 else 0
        rw [dif_neg (Nat.not_even_iff_odd.mpr hO), dif_pos hO]
      have hSub : a0 = ⟨τIndex j, by rw [hdτ j]; exact hO⟩ := Subtype.ext hj.symm
      rw [hSub]
      by_cases hmb2 : ⟨τIndex j, (by rw [hdτ j]; exact hO)⟩ ∈ mb.2
      · refine iff_of_true hmb2 ⟨j, ?_, rfl⟩
        rw [hnj, if_pos hmb2]
        exact one_ne_zero
      · refine iff_of_false hmb2 (fun h => ?_)
        obtain ⟨a', ha, haeq⟩ := h
        have haj : a' = j := τIndex.injective haeq
        subst haj
        rw [hnj, if_neg hmb2] at ha
        exact ha rfl
    · have hL : a0 ∉ mb.2 := by
        intro hm
        obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (hsupp.2 a0 hm)
        exact hr ⟨j, hj⟩
      have hR : ¬ ∃ a' : K, n a' ≠ 0 ∧ τIndex a' = a0.val := by
        rintro ⟨a', -, haeq⟩
        exact hr ⟨a', haeq⟩
      exact iff_of_false hL hR
  exact ⟨n, hnbound, Prod.ext h1 h2m⟩

end HodgeAtoms

