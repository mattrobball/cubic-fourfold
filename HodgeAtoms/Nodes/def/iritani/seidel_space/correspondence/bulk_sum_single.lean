module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api

public section
namespace HodgeAtoms

local notation "Index" => {a : ℕ // 0 < a}
local notation "BulkIndex[" d "]" => (({a : Index // Even (d a)} →₀ ℕ) ×
  Finset {a : Index // Odd (d a)})

/-- The convolution for an input supported at one curve class with no bulk variables
reduces to one summand, with positive Koszul sign. -/
theorem seidelBulkSum_single {M H V : Type} [Zero H] [AddCommGroup V] [Module ℂ V]
    (d : Index → ℕ) (q : M) (mb : BulkIndex[d])
    (x : M → BulkIndex[d] → H)
    (C : M → (Index →₀ ℕ) → H → V)
    (hx : ∀ t m, (t ≠ q ∨ m ≠ (0, ∅)) → x t m = 0)
    (hc : ∀ t m, C t m 0 = 0) :
    (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d],
      if bulkIndexExponent t.2.1 + bulkIndexExponent t.2.2 = bulkIndexExponent mb then
        ((bulkKoszulSign (fun a => (d a : ℤ))
          ((bulkIndexExponent t.2.1).toMultiset.sort ++
            (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
          C t.1 (bulkIndexExponent t.2.2) (x t.1 t.2.1)
      else 0) = C q (bulkIndexExponent mb) (x q (0, ∅)) := by
  classical
  have inj : Function.Injective (bulkIndexExponent (d := d)) := by
    intro m n h
    rw [bulkIndexExponent_eq, bulkIndexExponent_eq] at h
    have even (a : {a : Index // Even (d a)}) (s : Finset {a : Index // Odd (d a)}) :
        (∑ i ∈ s, Finsupp.single i.val (1 : ℕ)) a.val = 0 := by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => ?_
      exact (Nat.not_odd_iff_even.mpr a.property) (e.symm ▸ i.property)
    have he : m.1 = n.1 := by
      ext a
      have h' := DFunLike.congr_fun h a.val
      simpa only [Finsupp.add_apply, even a, add_zero,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective] using h'
    refine Prod.ext he ?_
    rw [he] at h
    have ho := add_left_cancel h
    ext a
    have h' := DFunLike.congr_fun ho a.val
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Subtype.val_inj,
      Finset.sum_ite_eq'] at h'
    by_cases hm : a ∈ m.2 <;> by_cases hn : a ∈ n.2 <;> simp [hm, hn] at h' ⊢
  rw [finsum_eq_single _ (q, (0, ∅), mb)]
  · simp only [bulkIndexExponent_zero_pair, zero_add, ↓reduceIte]
    have hs (word : List Index) (hw : word.Pairwise (· ≤ ·)) :
        bulkKoszulSign (fun a => (d a : ℤ)) word.get = 1 :=
      bulkKoszulSign_of_monotone _ _ (List.pairwise_iff_get.mp hw)
    rw [hs _ ?_, Int.cast_one, one_smul]
    rw [bulkIndexExponent_zero_pair, Finsupp.toMultiset_zero,
      Multiset.sort_zero, List.nil_append]
    exact Multiset.pairwise_sort _ _
  · rintro ⟨t, m, n⟩ hne
    dsimp only
    split
    next h =>
      by_cases h0 : t ≠ q ∨ m ≠ (0, ∅)
      · rw [hx t m h0, hc, smul_zero]
      have h0 : t = q ∧ m = (0, ∅) := by simpa using h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [bulkIndexExponent_zero_pair, zero_add] at h
      exact (hne (by rw [inj h])).elim
    next => rfl

end HodgeAtoms
