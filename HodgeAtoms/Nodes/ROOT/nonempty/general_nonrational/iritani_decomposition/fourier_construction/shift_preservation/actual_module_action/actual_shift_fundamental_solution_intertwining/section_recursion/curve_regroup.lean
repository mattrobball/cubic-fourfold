module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_three_split
public import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public section
namespace HodgeAtoms
open scoped Classical

/-- Reindex a nested splitting of either curve by the degree removed first. -/
theorem seidelCurveRegroup {D G M : Type} [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [AddCommGroup G] [AddCommMonoid M] (κ : D → G) (add : ∀ x y, κ (x+y) = κ x + κ y)
    (fin : ∀ t, {p : D × D | κ p.1 + κ p.2 = t}.Finite)
    (d b : G) (s : Finset D) (hs : ∀ e p q, κ e + κ p + κ q = d - b → e ∈ s)
    (F : D → D → D → M) (right : Bool) :
    (∑ e ∈ s, ∑ pq ∈ (fin (d - κ e - b)).toFinset, F e pq.1 pq.2) =
      ∑ pq ∈ (fin (d - b)).toFinset,
        ∑ ep ∈ Finset.antidiagonal (if right then pq.2 else pq.1),
          if right then F ep.1 pq.1 ep.2 else F ep.1 ep.2 pq.2 := by
  have shift (e p q : D) : κ p + κ q = d - κ e - b ↔ κ e + κ p + κ q = d - b := by
    rw [sub_right_comm d (κ e) b, eq_sub_iff_add_eq', add_assoc]
  rw [Finset.sum_sigma' s (fun e => (fin (d - κ e - b)).toFinset)
    (fun e pq => F e pq.1 pq.2)]
  cases right
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_sigma' (fin (d - b)).toFinset (fun pq => Finset.antidiagonal pq.1)
      (fun pq ep => F ep.1 ep.2 pq.2)]
    refine Finset.sum_nbij'
      (fun p => (⟨(p.1 + p.2.1, p.2.2), (p.1, p.2.1)⟩ : Sigma (fun _ : D × D => D × D)))
      (fun p => (⟨p.2.1, (p.2.2, p.1.2)⟩ : Sigma (fun _ : D => D × D)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨e,p,q⟩ h
      simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_antidiagonal, add] at h ⊢
      exact ⟨(shift e p q).mp h.2, trivial⟩
    · rintro ⟨⟨p,q⟩,e,z⟩ h
      simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_antidiagonal] at h ⊢
      obtain ⟨h,rfl⟩ := h
      rw [add] at h
      exact ⟨hs _ _ _ h, (shift _ _ _).mpr h⟩
    · intro p _
      rfl
    · rintro ⟨⟨p,q⟩,e,z⟩ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
      obtain ⟨_,rfl⟩ := h
      rfl
    · intro p _
      rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_sigma' (fin (d - b)).toFinset (fun pq => Finset.antidiagonal pq.2)
      (fun pq ep => F ep.1 pq.1 ep.2)]
    refine Finset.sum_nbij'
      (fun p => (⟨(p.2.1, p.1 + p.2.2), (p.1, p.2.2)⟩ : Sigma (fun _ : D × D => D × D)))
      (fun p => (⟨p.2.1, (p.1.1, p.2.2)⟩ : Sigma (fun _ : D => D × D)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨e,p,q⟩ h
      simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_antidiagonal, add] at h ⊢
      exact ⟨(by rw [← add_assoc, add_comm (κ p)]; exact (shift e p q).mp h.2), trivial⟩
    · rintro ⟨⟨p,q⟩,e,z⟩ h
      simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_antidiagonal] at h ⊢
      obtain ⟨h,rfl⟩ := h
      rw [add, ← add_assoc, add_comm (κ p)] at h
      exact ⟨hs _ _ _ h, (shift _ _ _).mpr h⟩
    · intro p _
      rfl
    · rintro ⟨⟨p,q⟩,e,z⟩ h
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
      obtain ⟨_,rfl⟩ := h
      rfl
    · intro p _
      rfl

end HodgeAtoms
