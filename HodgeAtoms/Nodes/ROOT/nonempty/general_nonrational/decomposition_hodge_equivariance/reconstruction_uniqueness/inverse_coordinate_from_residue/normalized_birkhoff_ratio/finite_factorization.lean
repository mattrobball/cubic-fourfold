module

public import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Finite.Lattice

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- If the lists of nonzero support elements summing to each element are finite, then the same
holds for the additive submonoid they generate. -/
theorem finiteFactorization_of_finite_support_lists
    {X : Type*} [AddCommGroup X] (s : Set X)
    (hL : ∀ x : X, {l : List X | (∀ y ∈ l, y ∈ s) ∧ l.sum = x}.Finite) :
    ∀ x ∈ AddSubmonoid.closure s,
      {fs : List X | (∀ y ∈ fs, y ∈ AddSubmonoid.closure s ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  classical
  -- all lists of chunk sums of a list
  let chunks : List X → Finset (List X) := fun t =>
    t.recOn {[]}
      (fun x xs ih =>
        ih.image (fun fs => x :: fs) ∪
          ih.biUnion (fun fs =>
            match fs with
            | [] => ∅
            | a :: rest => {(x + a) :: rest}))
  have mem_chunks_cons : ∀ (x : X) (t : List X) (fs : List X),
      fs ∈ chunks t → (x :: fs) ∈ chunks (x :: t) := by
    intro x t fs hfs
    simp only [chunks]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hfs)
  have mem_chunks_merge : ∀ (x : X) (t : List X) (a : X) (rest : List X),
      (a :: rest) ∈ chunks t → ((x + a) :: rest) ∈ chunks (x :: t) := by
    intro x t a rest hfs
    simp only [chunks]
    refine Finset.mem_union_right _ ?_
    refine Finset.mem_biUnion.mpr ⟨a :: rest, hfs, ?_⟩
    simp
  have mem_chunks_append : ∀ (r u : List X) (fs : List X),
      r ≠ [] → fs ∈ chunks u → (r.sum :: fs) ∈ chunks (r ++ u) := by
    intro r
    induction r with
    | nil => intro _ hs h; contradiction
    | cons x r' ih =>
      intro u fs hr hfs
      cases r' with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero, List.cons_append]
        exact mem_chunks_cons x u fs hfs
      | cons y r'' =>
        have hr' : (y :: r'') ≠ [] := List.cons_ne_nil _ _
        have h := ih u fs hr' hfs
        simp only [List.sum_cons] at h ⊢
        rw [show (x :: y :: r'') ++ u = x :: ((y :: r'') ++ u) by rfl]
        exact mem_chunks_merge x ((y :: r'') ++ u) ((y :: r'').sum) fs h
  -- choose a support-list representation for each element of the closure
  have mem_iff : ∀ y : X, y ∈ AddSubmonoid.closure s ↔
      ∃ l : List X, (∀ z ∈ l, z ∈ s) ∧ l.sum = y := by
    intro y
    constructor
    · intro hy
      have hy' : y ∈ (List.sum '' {l : List X | ∀ z ∈ l, z ∈ s} : Set X) := by
        rw [← AddSubmonoid.closure_eq_image_sum]
        exact hy
      obtain ⟨l, hl, hlsum⟩ := hy'
      exact ⟨l, hl, hlsum⟩
    · rintro ⟨l, hl, rfl⟩
      have : l.sum ∈ (AddSubmonoid.closure s : Set X) := by
        rw [AddSubmonoid.closure_eq_image_sum]
        exact ⟨l, hl, rfl⟩
      exact this
  let rep : X → List X := fun y =>
    if h : y ∈ AddSubmonoid.closure s then
      Classical.choose ((mem_iff y).mp h)
    else []
  have rep_entry : ∀ y, y ∈ AddSubmonoid.closure s → ∀ z ∈ rep y, z ∈ s := by
    intro y hy z hz
    have hspec := Classical.choose_spec ((mem_iff y).mp hy)
    simp only [rep, dite_eq_left hy] at hz
    exact hspec.1 z hz
  have rep_sum : ∀ y, y ∈ AddSubmonoid.closure s → (rep y).sum = y := by
    intro y hy
    have hspec := Classical.choose_spec ((mem_iff y).mp hy)
    simp only [rep, dite_eq_left hy]
    exact hspec.2
  have rep_ne_nil : ∀ y, y ∈ AddSubmonoid.closure s → y ≠ 0 → rep y ≠ [] := by
    intro y hy hy0 hnil
    apply hy0
    rw [← rep_sum y hy, hnil]
    rfl
  have sum_flatten_rep : ∀ fs : List X, (∀ y ∈ fs, y ∈ AddSubmonoid.closure s) →
      (fs.map rep).flatten.sum = fs.sum := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro hfs
      simp only [List.map_cons, List.flatten_cons, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero]
      rw [rep_sum y (hfs y (by simp)), ih (fun z hz => hfs z (List.mem_cons_of_mem y hz))]
  -- every decomposition of x is a chunk-sum list of a flattened representation list
  have mem_chunks_rep : ∀ (fs : List X),
      (∀ y ∈ fs, y ∈ AddSubmonoid.closure s) →
      (∀ y ∈ fs, y ≠ 0) →
      fs ∈ chunks ((fs.map rep).flatten) := by
    intro fs
    induction fs with
    | nil =>
      intro _ _
      simp [chunks]
    | cons y ys ih =>
      intro hfs hne
      have hy := hfs y (by simp)
      have hyne := hne y (by simp)
      have hrne : rep y ≠ [] := rep_ne_nil y hy hyne
      have hys : ∀ z ∈ ys, z ∈ AddSubmonoid.closure s :=
        fun z hz => hfs z (List.mem_cons_of_mem y hz)
      have hyne' : ∀ z ∈ ys, z ≠ 0 :=
        fun z hz => hne z (List.mem_cons_of_mem y hz)
      have ih' := ih hys hyne'
      simp only [List.map_cons, List.flatten_cons]
      simpa [rep_sum y hy] using
        (mem_chunks_append (rep y) (ys.map rep).flatten ys hrne ih')
  intro x hx
  let F := (hL x).toFinset
  have hsub :
      {fs : List X | (∀ y ∈ fs, y ∈ AddSubmonoid.closure s ∧ y ≠ 0) ∧ fs.sum = x} ⊆
        ⋃ t ∈ (F : Set (List X)), {y | y ∈ chunks t} := by
    intro fs hfs
    rcases hfs with ⟨hfsA, hsumx⟩
    let t := (fs.map rep).flatten
    have ht_entries : ∀ z ∈ t, z ∈ s := by
      intro z hz
      obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hz
      obtain ⟨y, hy, hl_eq⟩ := List.mem_map.mp hl
      rw [← hl_eq] at hzl
      exact rep_entry y (hfsA y hy).1 z hzl
    have ht_sum : t.sum = x := by
      have hsum_rep := sum_flatten_rep fs (fun y hy => (hfsA y hy).1)
      rw [hsum_rep, hsumx]
    have htF : t ∈ F := by
      change t ∈ (hL x).toFinset
      rw [Set.Finite.mem_toFinset]
      exact ⟨ht_entries, ht_sum⟩
    refine Set.mem_biUnion (Finset.mem_coe.mpr htF) ?_
    exact mem_chunks_rep fs (fun y hy => (hfsA y hy).1) (fun y hy => (hfsA y hy).2)
  exact (F.finite_toSet.biUnion fun t _ => (chunks t).finite_toSet).subset hsub

end HodgeAtoms
