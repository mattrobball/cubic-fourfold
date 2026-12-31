module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Closure

public section

namespace HodgeAtoms

/-- Two cuts of a topological space by two closed sets meeting in one point, each side
preconnected with the stated closures, are comparable: a point of one side's difference
lying in the other cut's difference on the same side forces one nesting or the other. -/
theorem qrrSeparatingCuts {X : Type} [TopologicalSpace X] (L R A B : Set X)
    (x y p q : X) (lc : IsClosed L) (rc : IsClosed R) (ac : IsClosed A) (bc : IsClosed B)
    (lr : L ∪ R = Set.univ) (ab : A ∪ B = Set.univ)
    (ix : L ∩ R = {x}) (iy : A ∩ B = {y})
    (lp : p ∈ L \ R) (ap : p ∈ A \ B) (rq : q ∈ R \ L) (bq : q ∈ B \ A)
    (cl : IsPreconnected (L \ R)) (cr : IsPreconnected (R \ L))
    (ca : IsPreconnected (A \ B)) (cb : IsPreconnected (B \ A))
    (dl : closure (L \ R) = L) (dr : closure (R \ L) = R)
    (da : closure (A \ B) = A) (db : closure (B \ A) = B) :
    (L ⊆ A ∧ B ⊆ R) ∨ (A ⊆ L ∧ R ⊆ B) := by
  have hx : x ∈ L ∩ R := by
    rw [ix]
    exact Set.mem_singleton_iff.mpr rfl
  have covAB : ∀ s : Set X, s ⊆ A ∪ B := by
    intro s a _
    rw [ab]
    exact Set.mem_univ _
  have covLR : ∀ s : Set X, s ⊆ L ∪ R := by
    intro s a _
    rw [lr]
    exact Set.mem_univ _
  by_cases hy : y ∈ L \ R
  · have hempty1 : (R \ L) ∩ (A ∩ B) = ∅ := by
      rw [iy]
      ext t
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, htL⟩, rfl⟩
      exact htL hy.1
    have hRBsub : R \ L ⊆ B := by
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp cr) A B ac bc
          (covAB _) hempty1 with h | h
      · exact absurd (h rq) bq.2
      · exact h
    have hRB : R ⊆ B := by
      rw [← dr]
      exact closure_minimal hRBsub bc
    have hxB : x ∈ B := hRB hx.2
    have hempty2 : (A \ B) ∩ (L ∩ R) = ∅ := by
      rw [ix]
      ext t
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, htB⟩, rfl⟩
      exact htB hxB
    have hALsub : A \ B ⊆ L := by
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp ca) L R lc rc
          (covLR _) hempty2 with h | h
      · exact h
      · exact absurd (h ap) lp.2
    have hAL : A ⊆ L := by
      rw [← da]
      exact closure_minimal hALsub lc
    exact Or.inr ⟨hAL, hRB⟩
  · have hempty1 : (L \ R) ∩ (A ∩ B) = ∅ := by
      rw [iy]
      ext t
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hLR, rfl⟩
      exact hy hLR
    have hLAsub : L \ R ⊆ A := by
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp cl) A B ac bc
          (covAB _) hempty1 with h | h
      · exact h
      · exact absurd (h lp) ap.2
    have hLA : L ⊆ A := by
      rw [← dl]
      exact closure_minimal hLAsub ac
    have hxA : x ∈ A := hLA hx.1
    have hempty2 : (B \ A) ∩ (L ∩ R) = ∅ := by
      rw [ix]
      ext t
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, htA⟩, rfl⟩
      exact htA hxA
    have hBRsub : B \ A ⊆ R := by
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp cb) L R lc rc
          (covLR _) hempty2 with h | h
      · exact absurd (h bq) rq.2
      · exact h
    have hBR : B ⊆ R := by
      rw [← db]
      exact closure_minimal hBRsub rc
    exact Or.inl ⟨hLA, hBR⟩

end HodgeAtoms
