module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- If finitely many sequences in a complex vector space each satisfy a backwards recurrence
with finitely many positive integer lags, then their sum also satisfies such a recurrence. -/
@[blueprint "HodgeAtoms.bigJFixed_jump_sum"]
theorem bigJFixed_jump_sum
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {ι : Type*} (s : Finset ι) (u : ι → ℤ → M)
    (hu : ∀ i ∈ s, ∃ (t : Finset ℕ) (c : ℕ → ℂ),
      ∀ k : ℤ, u i k = ∑ j ∈ t, c j • u i (k - ((j : ℤ) + 1))) :
    ∃ (t : Finset ℕ) (c : ℕ → ℂ),
      ∀ k : ℤ, (fun k => ∑ i ∈ s, u i k) k =
        ∑ j ∈ t, c j • (fun k => ∑ i ∈ s, u i k) (k - ((j : ℤ) + 1)) := by
  classical
  let op : Finset ℕ → (ℕ → ℂ) → (ℤ → M) → (ℤ → M) :=
    fun t c f k => ∑ j ∈ t, c j • f (k - ((j : ℤ) + 1))
  have op_add : ∀ (t : Finset ℕ) (c : ℕ → ℂ) (f g : ℤ → M),
      op t c (fun k => f k + g k) = fun k => op t c f k + op t c g k := by
    intro t c f g
    funext k
    simp only [op, smul_add, Finset.sum_add_distrib]
  have op_comp : ∀ (t₁ t₂ : Finset ℕ) (c₁ c₂ : ℕ → ℂ) (f : ℤ → M),
      op t₁ c₁ (op t₂ c₂ f) =
        fun k => ∑ p ∈ t₁ ×ˢ t₂, (c₁ p.1 * c₂ p.2) •
          f (k - (((p.1 + p.2 + 1 : ℕ) : ℤ) + 1)) := by
    intro t₁ t₂ c₁ c₂ f
    funext k
    simp only [op]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [smul_smul]
    rw [show k - ((j : ℤ) + 1) - ((l : ℤ) + 1) =
      k - (((j + l + 1 : ℕ) : ℤ) + 1) by push_cast; ring]
  have op_comm : ∀ (t₁ t₂ : Finset ℕ) (c₁ c₂ : ℕ → ℂ) (f : ℤ → M),
      op t₁ c₁ (op t₂ c₂ f) = op t₂ c₂ (op t₁ c₁ f) := by
    intro t₁ t₂ c₁ c₂ f
    funext k
    rw [congrFun (op_comp t₁ t₂ c₁ c₂ f) k,
      congrFun (op_comp t₂ t₁ c₂ c₁ f) k]
    rw [Finset.sum_product, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro l hl
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [mul_comm (c₁ j) (c₂ l)]
    congr 1
    rw [show j + l + 1 = l + j + 1 by omega]
  have hadd : ∀ (f g : ℤ → M),
      (∃ (t : Finset ℕ) (c : ℕ → ℂ), ∀ k, f k = op t c f k) →
      (∃ (t : Finset ℕ) (c : ℕ → ℂ), ∀ k, g k = op t c g k) →
      (∃ (t : Finset ℕ) (c : ℕ → ℂ),
        ∀ k, (fun k => f k + g k) k = op t c (fun k => f k + g k) k) := by
    intro f g hf hg
    rcases hf with ⟨t₁, c₁, hf⟩
    rcases hg with ⟨t₂, c₂, hg⟩
    let P : Finset (ℕ × ℕ) := t₁ ×ˢ t₂
    let gmap : ℕ × ℕ → ℕ := fun p => p.1 + p.2 + 1
    let C : Finset ℕ := P.image gmap
    let T : Finset ℕ := (t₁ ∪ t₂) ∪ C
    let d : ℕ → ℂ := fun m =>
      (if m ∈ t₁ then c₁ m else 0) + (if m ∈ t₂ then c₂ m else 0)
        - ∑ p ∈ P, if gmap p = m then c₁ p.1 * c₂ p.2 else 0
    refine ⟨T, d, ?_⟩
    intro k
    let w : ℤ → M := fun k => f k + g k
    have hf_op : op t₁ c₁ f = f := funext fun x => (hf x).symm
    have hg_op : op t₂ c₂ g = g := funext fun x => (hg x).symm
    have h1w : op t₁ c₁ w = fun k => op t₁ c₁ f k + op t₁ c₁ g k := op_add t₁ c₁ f g
    have h2w : op t₂ c₂ w = fun k => op t₂ c₂ f k + op t₂ c₂ g k := op_add t₂ c₂ f g
    have h12 : op t₁ c₁ (op t₂ c₂ w) =
        fun k => op t₁ c₁ (op t₂ c₂ f) k + op t₁ c₁ (op t₂ c₂ g) k := by
      rw [h2w, op_add]
    have hcompf : op t₁ c₁ (op t₂ c₂ f) = op t₂ c₂ f := by
      rw [op_comm t₁ t₂ c₁ c₂ f, hf_op]
    have hcompg : op t₁ c₁ (op t₂ c₂ g) = op t₁ c₁ g := by
      rw [hg_op]
    have h1wk : op t₁ c₁ w k = f k + op t₁ c₁ g k := by
      rw [congrFun h1w k, ← hf k]
    have h2wk : op t₂ c₂ w k = op t₂ c₂ f k + g k := by
      rw [congrFun h2w k, ← hg k]
    have h12k : op t₁ c₁ (op t₂ c₂ w) k = op t₂ c₂ f k + op t₁ c₁ g k := by
      rw [congrFun h12 k, hcompf, hcompg]
    have hid : w k = op t₁ c₁ w k + op t₂ c₂ w k - op t₁ c₁ (op t₂ c₂ w) k := by
      calc w k = f k + g k := rfl
        _ = (f k + op t₁ c₁ g k) + (op t₂ c₂ f k + g k) -
              (op t₂ c₂ f k + op t₁ c₁ g k) := by abel
        _ = op t₁ c₁ w k + op t₂ c₂ w k - op t₁ c₁ (op t₂ c₂ w) k := by
              rw [h1wk, h2wk, h12k]
    let F : ℕ → M := fun m => w (k - ((m : ℤ) + 1))
    have hsub1 : t₁ ⊆ T := by
      intro m hm
      simp [T, hm]
    have hsub2 : t₂ ⊆ T := by
      intro m hm
      simp [T, hm]
    have h1sum : ∑ m ∈ T, (if m ∈ t₁ then c₁ m else 0) • F m =
        ∑ j ∈ t₁, c₁ j • F j := by
      have hzero : ∀ m ∈ T, m ∉ t₁ → (if m ∈ t₁ then c₁ m else 0) • F m = 0 := by
        intro m hmT hmt
        simp [hmt]
      rw [← Finset.sum_subset hsub1 hzero]
      refine Finset.sum_congr rfl ?_
      intro m hm
      simp [hm]
    have h1 : ∑ m ∈ T, (if m ∈ t₁ then c₁ m else 0) • F m =
        op t₁ c₁ w k := by
      simpa [op, F] using h1sum
    have h2sum : ∑ m ∈ T, (if m ∈ t₂ then c₂ m else 0) • F m =
        ∑ j ∈ t₂, c₂ j • F j := by
      have hzero : ∀ m ∈ T, m ∉ t₂ → (if m ∈ t₂ then c₂ m else 0) • F m = 0 := by
        intro m hmT hmt
        simp [hmt]
      rw [← Finset.sum_subset hsub2 hzero]
      refine Finset.sum_congr rfl ?_
      intro m hm
      simp [hm]
    have h2 : ∑ m ∈ T, (if m ∈ t₂ then c₂ m else 0) • F m =
        op t₂ c₂ w k := by
      simpa [op, F] using h2sum
    have h3 : ∑ m ∈ T,
          (∑ p ∈ P, if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m =
        op t₁ c₁ (op t₂ c₂ w) k := by
      have h3a : ∑ m ∈ T,
            (∑ p ∈ P, if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m =
          ∑ p ∈ P, (c₁ p.1 * c₂ p.2) • F (gmap p) := by
        calc ∑ m ∈ T,
              (∑ p ∈ P, if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m
            = ∑ m ∈ T, ∑ p ∈ P,
                (if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m := by
                refine Finset.sum_congr rfl ?_
                intro m hm
                rw [Finset.sum_smul]
          _ = ∑ p ∈ P, ∑ m ∈ T,
                (if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m := by
                rw [Finset.sum_comm]
          _ = ∑ p ∈ P, (c₁ p.1 * c₂ p.2) • F (gmap p) := by
                refine Finset.sum_congr rfl ?_
                intro p hp
                have hmem : gmap p ∈ T := by
                  have h1 : gmap p ∈ C := Finset.mem_image_of_mem gmap hp
                  exact Finset.mem_union_right (t₁ ∪ t₂) h1
                have hite : ∀ m : ℕ,
                    (if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m =
                      if gmap p = m then (c₁ p.1 * c₂ p.2) • F m else 0 := by
                  intro m
                  split_ifs with h
                  · rfl
                  · rw [zero_smul]
                rw [Finset.sum_congr rfl (fun m hm => hite m), Finset.sum_ite_eq]
                simp [hmem]
      rw [h3a, congrFun (op_comp t₁ t₂ c₁ c₂ w) k]
    have hsplit : ∑ m ∈ T, d m • F m =
        (∑ m ∈ T, (if m ∈ t₁ then c₁ m else 0) • F m) +
          (∑ m ∈ T, (if m ∈ t₂ then c₂ m else 0) • F m) -
          (∑ m ∈ T,
            (∑ p ∈ P, if gmap p = m then c₁ p.1 * c₂ p.2 else 0) • F m) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro m hm
      simp only [d, add_smul, sub_smul]
    have hopT : op T d w k =
        op t₁ c₁ w k + op t₂ c₂ w k - op t₁ c₁ (op t₂ c₂ w) k := by
      change ∑ m ∈ T, d m • F m = _
      rw [hsplit, h1, h2, h3]
    change w k = op T d w k
    rw [hid, hopT]
  revert hu
  refine Finset.induction_on s ?_ ?_
  · intro hu
    refine ⟨∅, fun _ => 0, ?_⟩
    intro k
    simp
  · intro a s has ih hu
    have hua : ∃ (t : Finset ℕ) (c : ℕ → ℂ),
        ∀ k, u a k = op t c (u a) k := by
      rcases hu a (Finset.mem_insert_self a s) with ⟨t, c, h⟩
      exact ⟨t, c, by simpa [op] using h⟩
    have hus : ∃ (t : Finset ℕ) (c : ℕ → ℂ),
        ∀ k, (fun k => ∑ i ∈ s, u i k) k = op t c (fun k => ∑ i ∈ s, u i k) k := by
      have hsub : ∀ i ∈ s, ∃ (t : Finset ℕ) (c : ℕ → ℂ),
          ∀ k, u i k = ∑ j ∈ t, c j • u i (k - ((j : ℤ) + 1)) :=
        fun i hi => hu i (Finset.mem_insert_of_mem hi)
      rcases ih hsub with ⟨t, c, h⟩
      exact ⟨t, c, by simpa [op] using h⟩
    rcases hadd (u a) (fun k => ∑ i ∈ s, u i k) hua hus with ⟨t, c, h⟩
    refine ⟨t, c, ?_⟩
    intro k
    simpa [op, Finset.sum_insert has] using h k

end HodgeAtoms
