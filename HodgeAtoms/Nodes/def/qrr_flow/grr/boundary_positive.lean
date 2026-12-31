module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int

public section

namespace HodgeAtoms

/-- If the sets `C i` are, up to reindexing, among the sets `D j`, both families are
injective, every weight `w (D j)` is positive, and the total weights agree, then the
union of the `C i` equals the union of the `D j`. -/
theorem qrrCutWeightStrict {X I J : Type} [Fintype I] [Fintype J] (C : I → Set X) (D : J → Set X)
    (hC : Function.Injective C) (hD : Function.Injective D)
    (h : ∀ i, ∃ j, C i = D j) (w : Set X → ℤ) (pos : ∀ j, 0 < w (D j))
    (hw : ∑ i, w (C i) = ∑ j, w (D j)) :
  (⋃ i, C i) = ⋃ j, D j := by
  classical
  choose f hf using h
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply hC
    rw [hf a, hf b, hab]
  have hsum_image : ∑ j ∈ Finset.univ.image f, w (D j) = ∑ i, w (C i) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i _
      rw [hf i]
    · intro a _ b _ hab
      exact hf_inj hab
  have hsdiff := Finset.sum_sdiff (s₁ := Finset.univ.image f) (s₂ := Finset.univ)
    (f := fun j => w (D j)) (Finset.subset_univ _)
  rw [hsum_image, hw] at hsdiff
  have hcompl : ∑ j ∈ Finset.univ \ Finset.univ.image f, w (D j) = 0 :=
    add_eq_right.mp hsdiff
  have hempty : Finset.univ \ Finset.univ.image f = ∅ := by
    by_contra hne
    have hnonempty : (Finset.univ \ Finset.univ.image f).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp hne
    have hpos := Finset.sum_pos (s := Finset.univ \ Finset.univ.image f)
      (f := fun j => w (D j)) (fun j _ => pos j) hnonempty
    rw [hcompl] at hpos
    exact lt_irrefl 0 hpos
  have hsurj : Function.Surjective f := by
    intro j
    have hj : j ∈ Finset.univ.image f := by
      by_contra hjnot
      have hmem : j ∈ Finset.univ \ Finset.univ.image f :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjnot⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty j hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨f i, ?_⟩
    rw [← hf i]
    exact hi
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := hsurj j
    exact ⟨i, by rw [hf i]; exact hj⟩

end HodgeAtoms
