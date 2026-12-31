module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finsupp.SMul

public section

namespace HodgeAtoms

/-- Let `U` be a subgroup of an abelian group and `A` a set such that every finite subset of `A`
whose members are pairwise incongruent modulo `U` has at most `d` members. Then `A` has a finite
subset with at most `d` members which represents all classes of `A` modulo `U`. -/
private theorem exists_finset_representatives {M : Type*} [AddCommGroup M] (U : AddSubgroup M)
    (A : Set M) (d : ℕ) (hd : ∀ F : Finset M, (∀ s ∈ F, s ∈ A) →
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → s - t ∉ U) → F.card ≤ d) :
    ∃ F : Finset M, (∀ s ∈ F, s ∈ A) ∧ F.card ≤ d ∧ ∀ a ∈ A, ∃ k ∈ F, a - k ∈ U := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Finset M, (∀ s ∈ F, s ∈ A) ∧
    (∀ s ∈ F, ∀ t ∈ F, s ≠ t → s - t ∉ U) ∧ F.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hPd : ∀ n, P n → n ≤ d := by
    rintro n ⟨F, h1, h2, rfl⟩
    exact hd F h1 h2
  obtain ⟨F, h1, h2, h3⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le d) hP0
  refine ⟨F, h1, hd F h1 h2, fun a ha => ?_⟩
  by_contra hcon
  have hcon' : ∀ k ∈ F, a - k ∉ U := fun k hk hk' => hcon ⟨k, hk, hk'⟩
  have haF : a ∉ F := fun h => hcon' a h (by rw [sub_self]; exact zero_mem U)
  have hnew : P (F.card + 1) := by
    refine ⟨insert a F, ?_, ?_, Finset.card_insert_of_notMem haF⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ha
      · exact h1 s hs
    · intro s hs t ht hst
      rcases Finset.mem_insert.mp hs with hs' | hs' <;> rcases Finset.mem_insert.mp ht with ht' | ht'
      · exact absurd (hs'.trans ht'.symm) hst
      · exact hs' ▸ hcon' t ht'
      · intro h
        exact hcon' s hs' (by rw [← neg_sub, ← ht']; exact neg_mem h)
      · exact h2 s hs' t ht' hst
  have h4 := Nat.le_findGreatest (hPd _ hnew) hnew
  omega

/-- Let `U` be a subgroup of an abelian group and `A` a set such that every finite subset of `A`
whose members are pairwise incongruent modulo `U` has at most `d` members. Then there is a finite
subset `F` of `A` with at most `d` members, such that every sum of a member of `U` and a combination
of members of `A` with natural coefficients is the sum of a member of `U` and a combination
of the members of `F` with natural coefficients. -/
theorem exists_finset_generators_mod_subgroup {M : Type*} [AddCommGroup M] (U : AddSubgroup M)
    (A : Set M) (d : ℕ) (hd : ∀ F : Finset M, (∀ s ∈ F, s ∈ A) →
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → s - t ∉ U) → F.card ≤ d) :
    ∃ F : Finset M, (∀ s ∈ F, s ∈ A) ∧ Fintype.card F ≤ d ∧
      ∀ u ∈ U, ∀ c : A →₀ ℕ, ∃ u' ∈ U, ∃ c' : F → ℕ,
        u + c.sum (fun a n => n • a.1) = u' + ∑ k, c' k • k.1 := by
  classical
  obtain ⟨F, hFA, hcard, hF⟩ := exists_finset_representatives U A d hd
  refine ⟨F, hFA, by simpa using hcard, fun u hu c => ?_⟩
  choose g hgF hgU using fun a : A => hF a.1 a.2
  let g' : A → F := fun a => ⟨g a, hgF a⟩
  refine ⟨u + c.sum (fun a n => n • (a.1 - g a)), add_mem hu ?_, c.mapDomain g', ?_⟩
  · exact sum_mem fun a _ => nsmul_mem (hgU a) _
  · have h1 : ∑ k : F, (c.mapDomain g') k • k.1 = c.sum (fun a n => n • g a) := by
      rw [← Finsupp.sum_fintype (c.mapDomain g') (fun k n => n • k.1) (fun k => zero_nsmul _),
        Finsupp.sum_mapDomain_index (h := fun (k : F) (n : ℕ) => n • k.1)
          (fun k => zero_nsmul _) (fun k m n => add_nsmul _ _ _)]
    rw [h1, add_assoc, ← Finsupp.sum_add]
    congr 1
    refine Finsupp.sum_congr fun a _ => ?_
    rw [← nsmul_add, sub_add_cancel]

end HodgeAtoms
