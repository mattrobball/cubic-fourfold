module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CWComplex.Classical.Subcomplex

public section

open Set Metric Filter

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.child1"]
theorem assembled_retraction_continuous
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    [hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ)))]
    (Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))))
    (r : {x : EuclideanSpace ℝ (Fin n) //
      x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A)
    (hfix : ∀ x : A, r ⟨x.1, Or.inl x.2⟩ = x)
    (hOutside : ∀ x, x.1 ∉ A → ContinuousAt r x)
    (hApproach : ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x, x.1 ∉ A → dist x.1 a.1 < δ → dist (r x).1 a.1 < ε) :
    Continuous r := by
  classical
  have hfixPoint : ∀ z : {x : EuclideanSpace ℝ (Fin n) //
      x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))},
      (hz : z.1 ∈ A) → r z = ⟨z.1, hz⟩ := by
    intro z hz
    have hz' : z = ⟨z.1, Set.mem_union_left _ hz⟩ := Subtype.ext rfl
    calc
      r z = r ⟨z.1, Set.mem_union_left _ hz⟩ := congrArg r hz'
      _ = ⟨z.1, hz⟩ := by
        convert hfix ⟨z.1, hz⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hxA : x.1 ∈ A
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := hApproach ⟨x.1, hxA⟩ ε hε
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro y hy
    by_cases hyA : y.1 ∈ A
    · have hdist : dist (r y) (r x) = dist y x := by
        rw [hfixPoint y hyA, hfixPoint x hxA]
        simp only [Subtype.dist_eq]
      rw [hdist]
      exact hy.trans_le (min_le_right _ _)
    · have hdist : dist (r y) (r x) = dist (r y) ⟨x.1, hxA⟩ := by
        exact congrArg (fun z : A => dist (r y) z) (hfixPoint x hxA)
      rw [hdist]
      apply hcontrol y hyA
      exact hy.trans_le (min_le_left _ _)
  · exact hOutside x hxA

end HodgeAtoms
