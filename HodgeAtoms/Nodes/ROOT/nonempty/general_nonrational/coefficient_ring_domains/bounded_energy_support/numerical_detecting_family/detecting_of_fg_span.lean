module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

open AddMonoidHom Submodule

universe u v

/-- A finitely generated span of homomorphisms yields a finite detecting subfamily. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.detecting_of_fg_span"]
theorem detecting_of_fg_span {G : Type u} [AddCommGroup G] {ι : Type v}
    (φ : ι → (G →+ ℤ)) (hfg : (Submodule.span ℤ (Set.range φ)).FG) :
    ∃ (b : ℕ) (j : Fin b → ι),
      ∀ z : G, (∀ k, φ (j k) z = 0) → ∀ i, φ i z = 0 := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have hTmem : ∀ t : (G →+ ℤ), t ∈ T →
      ∃ (s : Finset ι) (c : ι → ℤ), t = ∑ i ∈ s, c i • φ i := by
    intro t ht
    have htSpan : t ∈ Submodule.span ℤ (Set.range φ) := by
      rw [← hT]
      exact Submodule.subset_span (by simpa using ht)
    clear ht
    induction htSpan using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, hi⟩ := ht
      refine ⟨{i}, fun j => if j = i then 1 else 0, ?_⟩
      rw [Finset.sum_singleton]
      simp [hi]
    | zero =>
      refine ⟨∅, 0, ?_⟩
      simp
    | add t s _ _ hts hss =>
      obtain ⟨st, ct, ht⟩ := hts
      obtain ⟨ss, cs, hs⟩ := hss
      refine ⟨st ∪ ss, fun j => (if j ∈ st then ct j else 0) + (if j ∈ ss then cs j else 0),
        ?_⟩
      rw [ht, hs]
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun j _ hj => by simp [hj])]
        apply Finset.sum_congr rfl
        intro j hj
        simp [hj]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun j _ hj => by simp [hj])]
        apply Finset.sum_congr rfl
        intro j hj
        simp [hj]
    | smul r t _ ht =>
      obtain ⟨s, c, ht⟩ := ht
      refine ⟨s, fun i => r * c i, ?_⟩
      rw [ht]
      simp only [Finset.smul_sum, ← mul_smul]
  choose f cf hf using hTmem
  let g : (G →+ ℤ) → Finset ι := fun t =>
    if ht : t ∈ T then f t ht else ∅
  let J : Finset ι := T.biUnion g
  have hJsub : ∀ t : (G →+ ℤ), ∀ ht : t ∈ T, f t ht ⊆ J := by
    intro t ht
    have hgt : g t = f t ht := dif_pos ht
    rw [← hgt]
    exact Finset.subset_biUnion_of_mem g ht
  have hTspan : ∀ t : (G →+ ℤ), t ∈ T → t ∈ Submodule.span ℤ (φ '' (J : Set ι)) := by
    intro t ht
    rw [hf t ht]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (hJsub t ht hi), rfl⟩
  have hspanEq : Submodule.span ℤ (Set.range φ) ≤
      Submodule.span ℤ (φ '' (J : Set ι)) := by
    rw [← hT]
    exact Submodule.span_le.mpr (fun t ht =>
      hTspan t (by simpa using ht))
  have hmemJ : ∀ i : ι, φ i ∈ Submodule.span ℤ (φ '' (J : Set ι)) :=
    fun i => hspanEq (Submodule.subset_span ⟨i, rfl⟩)
  have hcombo : ∀ x : (G →+ ℤ), x ∈ Submodule.span ℤ (φ '' (J : Set ι)) →
      ∃ c : ι → ℤ, x = ∑ i ∈ J, c i • φ i := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hiJ, rfl⟩ := hx
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hnotin
        exact (hnotin (Finset.mem_coe.mp hiJ)).elim
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | add x y _ _ hxx hyy =>
      obtain ⟨cx, hx⟩ := hxx
      obtain ⟨cy, hy⟩ := hyy
      refine ⟨fun i => cx i + cy i, ?_⟩
      rw [hx, hy, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [add_smul]
    | smul r x _ hx =>
      obtain ⟨c, hc⟩ := hx
      refine ⟨fun i => r * c i, ?_⟩
      rw [hc]
      simp only [Finset.smul_sum, ← mul_smul]
  let e := J.equivFin
  refine ⟨J.card, fun k => (e.symm k).1, ?_⟩
  intro z hz i
  have hJz : ∀ j ∈ J, φ j z = 0 := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, (e.symm k).1 = j := by
      use e ⟨j, hj⟩
      simp
    have hk0 := hz k
    simpa [hk] using hk0
  obtain ⟨c, hc⟩ := hcombo (φ i) (hmemJ i)
  rw [hc]
  let evalAt : (G →+ ℤ) →+ ℤ :=
    { toFun := fun f => f z, map_zero' := by simp, map_add' := by intro x y; simp }
  have hsum : evalAt (∑ j ∈ J, c j • φ j) = ∑ j ∈ J, evalAt (c j • φ j) :=
    map_sum evalAt _ _
  have hterm : ∀ j ∈ J, evalAt (c j • φ j) = 0 := by
    intro j hj
    show (c j • φ j) z = 0
    simp [hJz j hj]
  have hzero : evalAt (∑ j ∈ J, c j • φ j) = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero hterm
  exact hzero
