module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.excision_induction
import Mathlib.Data.List.Nodup

public section
open TopologicalSpace
namespace HodgeAtoms

/-- Excision on a closed filtration, keeping each finite stratum label at most once. -/
@[blueprint "HodgeAtoms.simple_word_of_filtered_excision"]
theorem simple_word_of_filtered_excision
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
    (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n)) (hanti : Antitone F)
    (himage : ∀ i, image i ⊆ F 1) (key : R → Option ℕ)
    (hfree : ∃ r, key r = none)
    (finite : ∀ k, 0 < k → (F k \ F (k + 1)).Nonempty →
      ∃ r, key r = some k ∧ ∀ i, image i ⊆ F k \ F (k + 1) →
        ∀ x, vanishes i (op i r x))
    (generic : ∀ C : Set X, IsClosed C → IsIrreducible C → (∀ k, 0 < k → C ⊆ F k) →
      ∃ (Z : Set X) (r : R), key r = none ∧ IsClosed Z ∧ Z ⊂ C ∧
        ∀ i, image i ⊆ C \ Z → ∀ x, vanishes i (op i r x)) :
    ∃ w : List R, (w.filterMap key).Nodup ∧ ∀ i x, vanishes i (w.foldr (op i) x) := by
  classical
  let C : ℕ → Closeds X := fun k => ⟨F k, hF k⟩
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range C) ⟨C 0, 0, rfl⟩
  let D := F (m + 1)
  have hD : IsClosed D := hF _
  have hle (k : ℕ) : D ⊆ F k := by
    rcases le_total k m with h | h
    · exact hanti (h.trans (Nat.le_succ m))
    · refine (hanti (Nat.le_succ m)).trans ?_
      by_contra hn
      exact hmin (C k) ⟨k, rfl⟩ (lt_of_le_not_ge (show C k ≤ C m from hanti h) hn)
  let J := {i : I // image i ⊆ D}
  let A := {r : R // key r = none}
  let kills (B : Set X) (w : List R) :=
    ∀ i, image i ⊆ B → ∀ x, vanishes i (w.foldr (op i) x)
  have stable : ∃ w : List A, ∀ i : J, ∀ x, vanishes i.val
      (w.foldr (fun a => op i.val a.val) x) := by
    apply exists_annihilating_word_of_noetherian_excision (fun i : J => image i.val)
      (fun i => M i.val) (fun i => vanishes i.val) (fun i (a : A) => op i.val a.val)
    · exact fun i => empty i.val
    · intro i Z hZ
      obtain ⟨u, z, res, push, hu, hz, hr, hp, he, hv⟩ :=
        excision i.val (Z ∩ D) (hZ.inter hD)
      refine ⟨⟨u, fun _ hx => i.property (hu hx).1⟩, ⟨z, fun _ hx => (hz hx).2⟩,
        res, push, ?_, fun _ hx => (hz hx).1, fun a => hr a.val, fun a => hp a.val, he, hv⟩
      exact fun _ hx => ⟨(hu hx).1, fun h => (hu hx).2 ⟨h, i.property (hu hx).1⟩⟩
    · intro B hB hirr
      by_cases hs : B ⊆ D
      · obtain ⟨Z, r, hr, hZ, ht, hv⟩ := generic B hB hirr (fun k _ => hs.trans (hle k))
        exact ⟨Z, ⟨r, hr⟩, hZ, ht, fun i => hv i.val⟩
      obtain ⟨r, hr⟩ := hfree
      refine ⟨B ∩ D, ⟨r, hr⟩, hB.inter hD,
        ⟨Set.inter_subset_left, fun h => hs (fun _ hx => (h hx).2)⟩, ?_⟩
      intro i hi x
      exact empty i.val (fun _ hx => ((hi hx).2 ⟨(hi hx).1, i.property hx⟩).elim) _
  obtain ⟨w, hw⟩ := stable
  have chain (n : ℕ) (v : List R) (hv : kills (F (n + 1)) v)
      (hd : (v.filterMap key).Nodup) (hb : ∀ k ∈ v.filterMap key, n < k) :
      ∃ a : List R, (a.filterMap key).Nodup ∧ kills (F 1) a := by
    induction n generalizing v with
    | zero => exact ⟨v, hd, hv⟩
    | succ n ih =>
      by_cases hn : (F (n + 1) \ F (n + 1 + 1)).Nonempty
      · obtain ⟨r, hr, hk⟩ := finite (n + 1) (Nat.succ_pos _) hn
        have he : (v ++ [r]).filterMap key = v.filterMap key ++ [n + 1] := by
          simp [List.filterMap_append, hr]
        apply ih (v ++ [r])
        · intro i hi x
          obtain ⟨u, z, res, push, hu, hz, hres, hp, hex, hzero⟩ :=
            excision i (F (n + 1 + 1)) (hF _)
          have ht := hk u (fun _ hx => ⟨hi (hu hx).1, (hu hx).2⟩) (res x)
          rw [hres] at ht
          obtain ⟨y, hy⟩ := hex _ ht
          rw [List.foldr_append, List.foldr_cons, List.foldr_nil, hy, List.foldr_hom push hp]
          exact hzero _ (hv z hz y)
        · rw [he, List.nodup_append]
          refine ⟨hd, by simp, ?_⟩
          intro a ha b hb'
          obtain rfl := List.mem_singleton.mp hb'
          exact (hb a ha).ne'
        · rw [he]
          intro k h
          rcases List.mem_append.mp h with hk' | hk'
          · exact Nat.lt_trans (Nat.lt_succ_self _) (hb k hk')
          · exact (List.mem_singleton.mp hk').symm ▸ Nat.lt_succ_self n
      · apply ih v _ hd (fun k h => Nat.lt_trans (Nat.lt_succ_self _) (hb k h))
        exact fun i hi => hv i (fun _ hx => Classical.byContradiction fun h => hn ⟨_, hi hx, h⟩)
  have hem : (w.map Subtype.val).filterMap key = [] := by
    clear hw
    induction w with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.filterMap_cons, a.property, ih]
  obtain ⟨v, hd, hv⟩ := chain m (w.map Subtype.val) (by
    intro i hi x
    rw [List.foldr_map]
    exact hw ⟨i, hi⟩ x) (by rw [hem]; simp) (by rw [hem]; simp)
  exact ⟨v, hd, fun i => hv i (himage i)⟩

end HodgeAtoms
