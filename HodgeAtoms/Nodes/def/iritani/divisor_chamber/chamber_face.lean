module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- On the face surviving reduction by the nonzero curve classes and the other generator,
every summand survives and is a nonnegative multiple of the remaining generator. -/
theorem divisorChamberFace_summand {G : Type*} [AddCommGroup G]
    (Q C : AddSubmonoid G) (s q : G)
    (hC : C = Q ⊔ AddSubmonoid.closure {s} ⊔ AddSubmonoid.closure {q})
    (l : G) (hl : l ∈ C ∧ l - q ∉ C ∧ ∀ d ∈ Q, d ≠ 0 → l - d ∉ C)
    (a : G) (ha : a ∈ C) (hrest : l - a ∈ C) :
    (a ∈ C ∧ a - q ∉ C ∧ ∀ d ∈ Q, d ≠ 0 → a - d ∉ C) ∧ ∃ n : ℕ, n • s = a := by
  have hsub (x : G) (hx : l - x ∉ C) : a - x ∉ C := by
    intro h
    apply hx
    rw [show l - x = (l - a) + (a - x) by abel]
    exact C.add_mem hrest h
  have hq := hsub q hl.2.1
  have hd (d : G) (h : d ∈ Q) (hne : d ≠ 0) := hsub d (hl.2.2 d h hne)
  refine ⟨⟨ha, hq, hd⟩, ?_⟩
  rw [hC] at ha
  obtain ⟨b, hb, c, hc, rfl⟩ := AddSubmonoid.mem_sup.mp ha
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hc
  cases k with
  | succ k =>
    exfalso
    apply hq
    rw [succ_nsmul, ← add_assoc, add_sub_cancel_right, hC]
    exact AddSubmonoid.mem_sup.mpr ⟨b, hb, k • q,
      AddSubmonoid.mem_closure_singleton.mpr ⟨k, rfl⟩, rfl⟩
  | zero =>
    obtain ⟨d, hdQ, t, ht, rfl⟩ := AddSubmonoid.mem_sup.mp hb
    have hd0 : d = 0 := by
      by_contra hne
      apply hd d hdQ hne
      rw [zero_nsmul, add_zero, add_comm d t, add_sub_cancel_right, hC]
      exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right ht)
    rw [hd0, zero_add, zero_nsmul, add_zero]
    exact AddSubmonoid.mem_closure_singleton.mp ht

end HodgeAtoms
