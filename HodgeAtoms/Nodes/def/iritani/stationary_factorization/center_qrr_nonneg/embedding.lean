module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import Mathlib.Data.List.Infix
import Mathlib.Data.Finsupp.Basic

public section
namespace HodgeAtoms

/-- An increasing relabelling of the variables preserves the signed bulk coefficient. -/
theorem descendantBulkCoefficient_embDomain {I J R : Type*} [LinearOrder I] [LinearOrder J]
    [AddCommGroup R] [Module ℚ R] (e : I ↪ J) (he : StrictMono e)
    (odd : J → Bool) (m : I →₀ ℕ) (C : List J → R) :
    descendantBulkCoefficient odd (m.embDomain e) C =
      descendantBulkCoefficient (fun i => odd (e i)) m (fun l => C (l.map e)) := by
  classical
  by_cases h : ∃ i ∈ m.support, odd (e i) = true ∧ 1 < m i
  · rw [descendantBulkCoefficient_of_repeated _ m _ h,
      descendantBulkCoefficient_of_repeated]
    obtain ⟨i,hi,ho,hm⟩ := h
    exact ⟨e i, by rw [Finsupp.support_embDomain]; exact Finset.mem_map_of_mem e hi,
      ho, by rwa [Finsupp.embDomain_apply_self]⟩
  have hn : ¬ ∃ j ∈ (m.embDomain e).support, odd j = true ∧ 1 < m.embDomain e j := by
    rw [Finsupp.support_embDomain]
    rintro ⟨j,hj,ho,hm⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    rw [Finsupp.embDomain_apply_self] at hm
    exact h ⟨i,hi,ho,hm⟩
  have hp : (m.embDomain e).toMultiset.toList.Perm (m.toMultiset.toList.map e) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList,
      Finsupp.embDomain_eq_mapDomain, Finsupp.toMultiset_map]
  have hw : (m.embDomain e).toMultiset.toList.permutations.toFinset =
      m.toMultiset.toList.permutations.toFinset.image (List.map e) := by
    rw [← List.toFinset_map, List.map_permutations]
    ext l
    simp only [List.mem_toFinset, List.mem_permutations]
    exact ⟨fun p => p.trans hp, fun p => p.trans hp.symm⟩
  have hinv (l : List I) : monomialInversionCount odd (l.map e) =
      monomialInversionCount (fun i => odd (e i)) l := by
    rw [monomialInversionCount_eq_tails, monomialInversionCount_eq_tails,
      List.map_tails, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    cases t with
    | nil => rfl
    | cons i t => simp only [Function.comp_apply, List.map_cons, List.countP_map,
        Function.comp_def, he.lt_iff_lt]
  rw [descendantBulkCoefficient_eq_sum_words _ _ _ hn,
    descendantBulkCoefficient_eq_sum_words _ _ _ h, hp.length_eq, List.length_map,
    hp.countP_eq, List.countP_map, hw, Finset.sum_image (List.map_injective_iff.mpr e.injective).injOn]
  simp only [hinv, Function.comp_def]

end HodgeAtoms
