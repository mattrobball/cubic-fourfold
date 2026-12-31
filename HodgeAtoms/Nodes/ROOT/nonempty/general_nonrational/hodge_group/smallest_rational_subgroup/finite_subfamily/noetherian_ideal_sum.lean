module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.LinearAlgebra.Finsupp.Span

@[expose] public section

universe u

@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_subfamily.noetherian_ideal_sum"]
theorem exists_finite_nonempty_iSup_ideal_eq_iSup
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Nonempty ι] (I : ι → Ideal R) :
    ∃ s : Finset ι, s.Nonempty ∧ (⨆ i ∈ s, I i) = ⨆ i, I i := by
  classical
  let J : Ideal R := ⨆ i, I i
  obtain ⟨g, hg⟩ := Ideal.fg_of_isNoetherianRing J
  have hmem (x : R) (hx : x ∈ (g : Set R)) :
      ∃ s : Finset ι, x ∈ ⨆ i ∈ s, I i := by
    refine Submodule.mem_iSup_iff_exists_finset.mp ?_
    change x ∈ J
    rw [← hg]
    exact Ideal.subset_span hx
  let chosen (x : R) : Finset ι :=
    if hx : x ∈ (g : Set R) then Classical.choose (hmem x hx) else ∅
  have hchosen (x : R) (hx : x ∈ (g : Set R)) :
      x ∈ ⨆ i ∈ chosen x, I i := by
    dsimp [chosen]
    rw [dif_pos hx]
    exact Classical.choose_spec (hmem x hx)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let s : Finset ι := insert i₀ (g.biUnion chosen)
  have hchosen_subset (x : R) (hx : x ∈ (g : Set R)) : chosen x ⊆ s := by
    intro i hi
    change i ∈ insert i₀ (g.biUnion chosen)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, hi⟩)
  have hgen (x : R) (hx : x ∈ (g : Set R)) : x ∈ ⨆ i ∈ s, I i := by
    have hmono : (⨆ i ∈ chosen x, I i) ≤ ⨆ i ∈ s, I i := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup_of_le i (le_iSup_of_le (hchosen_subset x hx hi) le_rfl)
    exact hmono (hchosen x hx)
  have hJ_le : J ≤ ⨆ i ∈ s, I i := by
    rw [← hg]
    apply Ideal.span_le.mpr
    intro x hx
    exact hgen x hx
  have hK_le : (⨆ i ∈ s, I i) ≤ J := by
    refine iSup_le fun i => iSup_le fun _ => ?_
    exact le_iSup I i
  exact ⟨s, by simp [s], le_antisymm hK_le hJ_le⟩
