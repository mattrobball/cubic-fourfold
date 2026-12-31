module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
public import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.OrderOfElement

/-!
# Points of a closed subset without proper generizations
-/

public section

open TopologicalSpace

namespace HodgeAtoms

/-- In a noetherian sober space, a closed subset has only finitely many points without proper
generizations in this subset. -/
theorem finite_setOf_forall_specializes_eq {α : Type*} [TopologicalSpace α] [QuasiSober α]
    [T0Space α] [NoetherianSpace α] {Z : Set α} (hZ : IsClosed Z) :
    {y | y ∈ Z ∧ ∀ z ∈ Z, z ⤳ y → z = y}.Finite := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact Set.toFinite _
  obtain ⟨S, hS, hcl, hirr, hZS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine (Set.Finite.image (fun t : Set α =>
    if h : IsIrreducible t then h.genericPoint else Classical.arbitrary α) hS).subset ?_
  rintro y ⟨hyZ, hy⟩
  obtain ⟨t, ht, hyt⟩ : y ∈ ⋃₀ S := hZS ▸ hyZ
  refine ⟨t, ht, ?_⟩
  have h4 := hirr t ht
  have h5 := h4.isGenericPoint_genericPoint (hcl t ht)
  simp only [h4, dite_eq_left]
  exact hy _ (hZS ▸ Set.mem_sUnion_of_mem h5.mem ht) (h5.specializes hyt)

/-- In a noetherian sober space, some positive power of every permutation which preserves
specialization and a closed subset `Z` fixes a given point of `Z` without proper generizations in
`Z`, and this power does not depend on the permutation. -/
theorem exists_pow_apply_eq {α : Type*} [TopologicalSpace α] [QuasiSober α] [T0Space α]
    [NoetherianSpace α] {Z : Set α} (hZ : IsClosed Z) {x : α} (hx : x ∈ Z)
    (hmax : ∀ z ∈ Z, z ⤳ x → z = x) :
    ∃ k : ℕ, 0 < k ∧ ∀ f : Equiv.Perm α, (∀ y, f y ∈ Z ↔ y ∈ Z) →
      (∀ y z, f y ⤳ f z ↔ y ⤳ z) → (f ^ k) x = x := by
  classical
  let F : Set α := {y | y ∈ Z ∧ ∀ z ∈ Z, z ⤳ y → z = y}
  have hF : F.Finite := finite_setOf_forall_specializes_eq hZ
  have hfin : Finite F := hF
  refine ⟨Nat.card (Equiv.Perm F), Nat.card_pos, fun f hfZ hfs => ?_⟩
  have hfF : ∀ y, f y ∈ F ↔ y ∈ F := by
    intro y
    refine and_congr (hfZ y) ⟨fun h z hz hzy => f.injective (h _ ((hfZ z).2 hz)
      ((hfs z y).2 hzy)), fun h z hz hzy => ?_⟩
    obtain ⟨z, rfl⟩ := f.surjective z
    exact congrArg f (h z ((hfZ z).1 hz) ((hfs z y).1 hzy))
  have h1 : (f.subtypePerm hfF) ^ Nat.card (Equiv.Perm F) = 1 := pow_card_eq_one'
  rw [Equiv.Perm.subtypePerm_pow] at h1
  exact congrArg Subtype.val (congrArg (fun g : Equiv.Perm F => g ⟨x, hx, hmax⟩) h1)

end HodgeAtoms
