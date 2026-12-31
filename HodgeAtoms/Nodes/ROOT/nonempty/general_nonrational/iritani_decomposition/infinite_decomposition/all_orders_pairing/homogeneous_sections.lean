module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition

/-!
Sections with coefficients in a graded ring are sums of homogeneous sections.
-/

public section

open scoped DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

/-- Every section with coefficients in a graded ring is a finite sum of homogeneous sections. -/
theorem mem_closure_homogeneous_sections {R K : Type} [Ring R] [Fintype K]
    (grading : ℤ × ZMod 2 → Submodule ℤ R) [GradedRing grading] (deg : K → ℕ) (par : K → ZMod 2)
    (f : K → R) :
    f ∈ AddSubmonoid.closure {f' : K → R | ∃ (w : ℤ) (p : ZMod 2),
      ∀ i, f' i ∈ grading (w - (deg i : ℤ), p - par i)} := by
  classical
  letI hD : DirectSum.Decomposition (fun v : ℤ × ZMod 2 =>
      AddSubgroup.pi Set.univ (fun i : K =>
        (grading (v - ((deg i : ℤ), par i))).toAddSubgroup)) :=
    HodgeAtoms.Nodes.Concepts.PiGradedDecomposition.piGradedDecomposition grading
      (fun i => ((deg i : ℤ), par i))
  rw [← DirectSum.sum_support_decompose (fun v : ℤ × ZMod 2 =>
      AddSubgroup.pi Set.univ (fun i : K =>
        (grading (v - ((deg i : ℤ), par i))).toAddSubgroup)) f]
  exact AddSubmonoid.sum_mem _ fun v _ => AddSubmonoid.subset_closure ⟨v.1, v.2, fun i =>
    (DirectSum.decompose (fun v : ℤ × ZMod 2 =>
      AddSubgroup.pi Set.univ (fun i : K =>
        (grading (v - ((deg i : ℤ), par i))).toAddSubgroup)) f v).2 i (Set.mem_univ i)⟩

end HodgeAtoms.BlowupCoefficientRings
