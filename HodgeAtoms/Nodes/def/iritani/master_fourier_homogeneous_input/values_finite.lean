module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Lists over a finite set of length at most `n` form a finite set. -/
private theorem finite_lists_length_le {α : Type*} (s : Set α) (hs : s.Finite) (n : ℕ) :
    {fs : List α | (∀ a ∈ fs, a ∈ s) ∧ fs.length ≤ n}.Finite := by
  induction n with
  | zero =>
    have hsub : {fs : List α | (∀ a ∈ fs, a ∈ s) ∧ fs.length ≤ 0} ⊆ {[]} := by
      intro fs hfs
      simp only [Set.mem_ofPred_eq] at hfs
      rcases fs with _ | ⟨a, fs⟩
      · simp
      · simp at hfs
    exact Set.Finite.subset (Set.finite_singleton _) hsub
  | succ n ih =>
    have hsub : {fs : List α | (∀ a ∈ fs, a ∈ s) ∧ fs.length ≤ n + 1} ⊆
        {[]} ∪ ⋃ a ∈ s, (List.cons a) '' {fs : List α | (∀ a ∈ fs, a ∈ s) ∧ fs.length ≤ n} := by
      intro fs hfs
      simp only [Set.mem_ofPred_eq] at hfs
      rcases fs with _ | ⟨a, fs⟩
      · simp
      · refine Set.mem_union_right _ ?_
        simp only [Set.mem_iUnion, Set.mem_image]
        refine ⟨a, hfs.1 a (by simp), fs, ⟨fun b hb => hfs.1 b (by simp [hb]), ?_⟩, rfl⟩
        simp only [List.length_cons] at hfs
        omega
    refine Set.Finite.subset ?_ hsub
    exact (Set.finite_singleton _).union (Set.Finite.biUnion hs fun a _ => ih.image _)

/-- Finitely many decompositions of an element of a submonoid into nonzero pieces, given a
superadditive energy that is positive on nonzero pieces and has finite sublevel sets over the
pieces that can occur in a decomposition of a fixed element. -/
@[blueprint "master_fourier_homogeneous_input_values_finite"]
theorem AddSubmonoid.finite_lists_sum {α : Type*} [AddCommMonoid α]
    (A : AddSubmonoid α) (E : α → ℝ) (P : α → α → Prop)
    (hE0 : ∀ y ∈ A, 0 ≤ E y)
    (hEpos : ∀ y ∈ A, y ≠ 0 → 0 < E y)
    (hEsuper : ∀ x ∈ A, ∀ y ∈ A, E x + E y ≤ E (x + y))
    (hP : ∀ y z, y ∈ A → z ∈ A → P y (y + z))
    (hfin : ∀ x, {y ∈ A | E y ≤ E x ∧ P y x}.Finite)
    {x : α} (_hx : x ∈ A) :
    {fs : List α | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  classical
  have hgen : ∀ l : List α, (∀ z ∈ l, z ∈ A) → (l.map E).sum ≤ E l.sum := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact hE0 0 A.zero_mem
    | cons a l ih =>
      have ha : a ∈ A := hl a (by simp)
      have hlA : ∀ z ∈ l, z ∈ A := fun z hz => hl z (by simp [hz])
      have hsumA : l.sum ∈ A := list_sum_mem hlA
      simp only [List.map_cons, List.sum_cons]
      calc E a + (l.map E).sum ≤ E a + E l.sum := by have h := ih hlA; linarith
        _ ≤ E (a + l.sum) := hEsuper a ha l.sum hsumA
        _ = E (a :: l).sum := by simp
  have hpiece : ∀ fs : List α, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → fs.sum = x →
      ∀ y ∈ fs, y ∈ A ∧ E y ≤ E x ∧ P y x := by
    intro fs hfs hsum y hy
    have hsumE : (fs.map E).sum ≤ E x := by
      rw [← hsum]
      exact hgen fs (fun z hz => (hfs z hz).1)
    have hEy_le : E y ≤ (fs.map E).sum := by
      have hnonneg : ∀ z ∈ fs.map E, 0 ≤ z := by
        intro z hz
        rw [List.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact hE0 w (hfs w hw).1
      exact List.single_le_sum hnonneg _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    have hPx : P y x := by
      obtain ⟨l₁, l₂, hfs'⟩ := List.append_of_mem hy
      have hrestA : (l₁ ++ l₂).sum ∈ A := by
        apply list_sum_mem
        intro z hz
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact (hfs z (by rw [hfs']; simp [hz])).1
        · exact (hfs z (by rw [hfs']; simp [hz])).1
      have hsplit : fs.sum = y + (l₁ ++ l₂).sum := by
        rw [hfs']
        simp only [List.sum_append, List.sum_cons]
        ac_rfl
      have hPy := hP y (l₁ ++ l₂).sum (hfs y hy).1 hrestA
      have htot : y + (l₁ ++ l₂).sum = x := by rw [← hsplit]; exact hsum
      rwa [htot] at hPy
    exact ⟨(hfs y hy).1, hEy_le.trans hsumE, hPx⟩
  have hS := hfin x
  obtain ⟨ε, hεpos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ {y ∈ A | E y ≤ E x ∧ P y x}, y ≠ 0 → ε ≤ E y := by
    by_cases hS0 : {y ∈ A | E y ≤ E x ∧ P y x} ⊆ {0}
    · exact ⟨1, one_pos, fun y hy hy0 => absurd (hS0 hy) (by simp [hy0])⟩
    · rw [Set.not_subset] at hS0
      obtain ⟨y0, hy0S, hy0ne⟩ := hS0
      have hfin' : ({y ∈ A | E y ≤ E x ∧ P y x} \ {0}).Finite :=
        hS.subset Set.sdiff_subset
      have hne : ({y ∈ A | E y ≤ E x ∧ P y x} \ {0}).Nonempty :=
        ⟨y0, hy0S, by simp [hy0ne]⟩
      obtain ⟨y₁, hy₁, hmin⟩ := Set.exists_min_image _ E hfin' hne
      have hy₁S : y₁ ∈ {y ∈ A | E y ≤ E x ∧ P y x} := hy₁.1
      have hy₁ne : y₁ ≠ 0 := hy₁.2
      refine ⟨E y₁, hEpos y₁ hy₁S.1 hy₁ne, fun y hy hy0 => ?_⟩
      exact hmin y ⟨hy, by simp [hy0]⟩
  have hlen : ∀ fs : List α, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → fs.sum = x →
      (fs.length : ℝ) * ε ≤ E x := by
    intro fs hfs hsum
    have hsumE : (fs.map E).sum ≤ E x := by
      rw [← hsum]
      exact hgen fs (fun z hz => (hfs z hz).1)
    have hstep : ∀ l : List α, (∀ y ∈ l, y ∈ {y ∈ A | E y ≤ E x ∧ P y x} ∧ y ≠ 0) →
        (l.length : ℝ) * ε ≤ (l.map E).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a (by simp)
        have hEage : ε ≤ E a := hε a ha.1 ha.2
        have ih' := ih (fun z hz => hl z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith
    have hmemS : ∀ y ∈ fs, y ∈ {y ∈ A | E y ≤ E x ∧ P y x} ∧ y ≠ 0 := by
      intro y hy
      have hp := hpiece fs hfs hsum y hy
      exact ⟨⟨hp.1, hp.2.1, hp.2.2⟩, (hfs y hy).2⟩
    exact (hstep fs hmemS).trans hsumE
  obtain ⟨n, hn⟩ := exists_nat_gt (E x / ε)
  have hn' : E x < n * ε := by
    rw [div_lt_iff₀ hεpos] at hn
    linarith [hn.le]
  refine Set.Finite.subset (finite_lists_length_le _ hS n) ?_
  intro fs hfs
  simp only [Set.mem_ofPred_eq] at hfs ⊢
  have hle := hlen fs hfs.1 hfs.2
  have hlen' : fs.length ≤ n := by
    by_contra hcon
    push Not at hcon
    have h1 : (n : ℝ) * ε ≤ (fs.length : ℝ) * ε := by
      apply mul_le_mul_of_nonneg_right _ hεpos.le
      exact_mod_cast hcon.le
    linarith [hn', hle, h1]
  refine ⟨fun y hy => ?_, hlen'⟩
  have hp := hpiece fs hfs.1 hfs.2 y hy
  exact ⟨hp.1, hp.2.1, hp.2.2⟩

end HodgeAtoms
