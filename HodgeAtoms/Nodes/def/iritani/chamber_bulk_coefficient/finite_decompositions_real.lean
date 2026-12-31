module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- An element of a submonoid has finitely many decompositions into nonzero elements, when it
has finitely many decompositions into two elements and there is a real rank which is positive on
the nonzero elements. The finitely many possible summands have a least possible positive rank,
so every list of summands has bounded length. -/
@[blueprint "HodgeAtoms.finite_decompositions_real"]
theorem finite_decompositions_real {G : Type*} [AddCommMonoid G] (A : AddSubmonoid G)
    (rk : G →+ ℝ) (hrk : ∀ y ∈ A, y ≠ 0 → 0 < rk y)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ ∃ y' ∈ A, y + y' = x}.Finite) (x : G) (hx : x ∈ A) :
    {fs : List G | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  classical
  have hrk0 : ∀ y ∈ A, 0 ≤ rk y := fun y hy => by
    by_cases h : y = 0
    · rw [h, map_zero]
    · exact (hrk y hy h).le
  have hmem : ∀ fs : List G, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → fs.sum ∈ A := fun fs h =>
    A.list_sum_mem fun y hy => (h y hy).1
  have hsum : ∀ fs : List G, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) →
      ∀ y ∈ fs, ∃ y' ∈ A, y + y' = fs.sum := by
    intro fs h y hy
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
    refine ⟨(l₁ ++ l₂).sum, hmem _ fun z hz => h z ?_, ?_⟩
    · rcases List.mem_append.mp hz with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
    · rw [List.sum_append, List.sum_append, List.sum_cons, add_left_comm]
  let S : Finset G := (hfin x hx).toFinset
  have hS : ∀ y ∈ S, y ∈ A ∧ ∃ y' ∈ A, y + y' = x :=
    fun y hy => (hfin x hx).mem_toFinset.mp hy
  have hparts : ∀ fs : List G, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → fs.sum = x →
      ∀ y ∈ fs, y ∈ S ∧ y ≠ 0 := by
    intro fs h hsumx y hy
    have h' := hsum fs h y hy
    rw [hsumx] at h'
    exact ⟨(hfin x hx).mem_toFinset.mpr ⟨(h y hy).1, h'⟩, (h y hy).2⟩
  let S₀ : Finset G := S.filter (fun y => y ≠ 0)
  have hS₀ : ∀ y ∈ S₀, y ∈ A ∧ y ≠ 0 ∧ 0 < rk y := by
    intro y hy
    have hyS := Finset.mem_filter.mp hy
    obtain ⟨hyA, -⟩ := hS y hyS.1
    exact ⟨hyA, hyS.2, hrk y hyA hyS.2⟩
  by_cases hempty : S₀ = ∅
  · refine Set.Finite.subset (Set.finite_singleton []) fun fs hfs => ?_
    obtain ⟨hfsA, hfsx⟩ := hfs
    have hempty' : fs = [] := by
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil fs hne
      have ⟨hyS, hy0⟩ := hparts fs hfsA hfsx y hy
      have : y ∈ (∅ : Finset G) := hempty ▸ Finset.mem_filter.mpr ⟨hyS, hy0⟩
      exact (by simp : y ∉ (∅ : Finset G)) this
    exact Set.mem_singleton_iff.mpr hempty'
  · let T : Finset ℝ := S₀.image rk
    have hTne : T.Nonempty := Finset.image_nonempty.mpr (Finset.nonempty_of_ne_empty hempty)
    have hrT : T.min' hTne ∈ T := Finset.min'_mem T hTne
    have hr_pos : 0 < T.min' hTne := by
      rw [Finset.mem_image] at hrT
      obtain ⟨y, hyS₀, hyeq⟩ := hrT
      rw [← hyeq]
      exact (hS₀ y hyS₀).2.2
    have hr_le : ∀ y ∈ S₀, T.min' hTne ≤ rk y := fun y hy =>
      Finset.min'_le T (rk y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    have hlen : ∀ fs : List G, (∀ y ∈ fs, y ∈ S₀) → (fs.length : ℝ) * T.min' hTne ≤ rk fs.sum := by
      intro fs
      induction fs with
      | nil => intro _; simp
      | cons y fs ih =>
        intro h
        have h1 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
        have hyr : T.min' hTne ≤ rk y := hr_le y (h y List.mem_cons_self)
        rw [List.sum_cons, map_add, List.length_cons]
        push_cast
        rw [add_mul, one_mul]
        linarith [h1, hyr]
    have h1 := (List.finite_length_le ↥S (Nat.floor (rk x / T.min' hTne))).image
      (List.map Subtype.val)
    refine h1.subset fun fs hfs => ?_
    obtain ⟨hfsA, hfsx⟩ := hfs
    have hlenS : ∀ y ∈ fs, y ∈ S ∧ y ≠ 0 := fun y hy => hparts fs hfsA hfsx y hy
    refine ⟨fs.attach.map fun y => ⟨y.1, (hlenS y.1 y.2).1⟩, ?_, ?_⟩
    · refine Set.mem_ofPred_eq.mpr ?_
      rw [List.length_map, List.length_attach]
      have hall : ∀ y ∈ fs, y ∈ S₀ := fun y hy =>
        Finset.mem_filter.mpr ⟨(hlenS y hy).1, (hlenS y hy).2⟩
      have hbound := hlen fs hall
      rw [hfsx] at hbound
      exact Nat.le_floor ((le_div_iff₀ hr_pos).mpr hbound)
    · rw [List.map_map]
      exact List.attach_map_subtype_val fs

end HodgeAtoms
