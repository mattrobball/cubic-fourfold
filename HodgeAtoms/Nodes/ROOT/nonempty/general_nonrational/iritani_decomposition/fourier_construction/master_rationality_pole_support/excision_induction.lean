module

public import Mathlib.Topology.NoetherianSpace

public section

open TopologicalSpace

namespace HodgeAtoms

/-- Uniform annihilation by Noetherian induction and excision. A test may carry
classes in different degrees, so vanishing is a predicate (for a graded class
it means that its component is zero). Only the individual operators need to
commute with restriction and pushforward. The same word works for every test,
even if the family of tests has unbounded dimensions. -/
theorem exists_annihilating_word_of_noetherian_excision
    {X I R : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (image : I → Set X) (M : I → Type*) (vanishes : ∀ i, M i → Prop)
    (op : ∀ i, R → M i → M i)
    (empty : ∀ i, image i ⊆ ∅ → ∀ x, vanishes i x)
    (excision : ∀ (i : I) (Z : Set X), IsClosed Z →
      ∃ (u z : I) (res : M i → M u) (push : M z → M i),
        image u ⊆ image i \ Z ∧ image z ⊆ Z ∧
        (∀ r x, op u r (res x) = res (op i r x)) ∧
        (∀ r y, op i r (push y) = push (op z r y)) ∧
        (∀ x, vanishes u (res x) → ∃ y, x = push y) ∧
        (∀ y, vanishes z y → vanishes i (push y)))
    (generic : ∀ C : Set X, IsClosed C → IsIrreducible C →
      ∃ (Z : Set X) (r : R), IsClosed Z ∧ Z ⊂ C ∧
        ∀ i, image i ⊆ C \ Z → ∀ x, vanishes i (op i r x)) :
    ∃ w : List R, ∀ i x, vanishes i (w.foldr (op i) x) := by
  classical
  let kills (C : Set X) (w : List R) :=
    ∀ i, image i ⊆ C → ∀ x, vanishes i (w.foldr (op i) x)
  have glue (C Z : Set X) (hZ : IsClosed Z) (a b : List R)
      (ha : kills (C \ Z) a) (hb : kills Z b) : kills C (b ++ a) := by
    intro i hi x
    obtain ⟨u, z, res, push, hu, hz, hr, hp, hex, hzero⟩ := excision i Z hZ
    have hv := ha u (fun _ hx => ⟨hi (hu hx).1, (hu hx).2⟩) (res x)
    rw [List.foldr_hom res hr] at hv
    obtain ⟨y, hy⟩ := hex _ hv
    rw [List.foldr_append, hy, List.foldr_hom push hp]
    exact hzero _ (hb z hz y)
  have allClosed (C : Closeds X) : ∃ w, kills (C : Set X) w := by
    apply wellFounded_lt.induction C
    clear C
    intro C ih
    by_cases hne : (C : Set X).Nonempty
    · by_cases hirr : IsPreirreducible (C : Set X)
      · obtain ⟨Z, r, hZ, hlt, hr⟩ := generic C C.isClosed ⟨hne, hirr⟩
        obtain ⟨b, hb⟩ := ih ⟨Z, hZ⟩ (lt_of_le_not_ge hlt.1 hlt.2)
        exact ⟨b ++ [r], glue C Z hZ [r] b hr hb⟩
      simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hirr
      obtain ⟨A, B, hA, hB, hcover, hnA, hnB⟩ := hirr
      have smaller (T : Set X) (ht : IsClosed T) (hn : ¬ (C : Set X) ⊆ T) :
          (⟨(C : Set X) ∩ T, C.isClosed.inter ht⟩ : Closeds X) < C :=
        lt_of_le_not_ge Set.inter_subset_left fun h => hn fun _ hx => (h hx).2
      obtain ⟨a, ha⟩ := ih _ (smaller A hA hnA)
      obtain ⟨b, hb⟩ := ih _ (smaller B hB hnB)
      refine ⟨b ++ a, glue C ((C : Set X) ∩ B) (C.isClosed.inter hB) a b ?_ hb⟩
      intro i hi
      apply ha i
      intro x hx
      obtain ⟨hc, hn⟩ := hi hx
      exact ⟨hc, (hcover hc).resolve_right fun h => hn ⟨hc, h⟩⟩
    · have he := Set.not_nonempty_iff_eq_empty.mp hne
      rw [he]
      exact ⟨[], empty⟩
  obtain ⟨w, hw⟩ := allClosed ⊤
  exact ⟨w, fun i => hw i (Set.subset_univ _)⟩

end HodgeAtoms
