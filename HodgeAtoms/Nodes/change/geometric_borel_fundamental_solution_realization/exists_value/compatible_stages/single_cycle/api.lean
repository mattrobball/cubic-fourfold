module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api

public section

open AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- The one-class formula, with the dimension specified before reindexing. -/
theorem finiteBorelDescendantCoefficient_eq_stageEvaluationCycle
    {D : Type*} [Zero D] {n a b : ℕ} {Y B : TopCat}
    (d : D) (hs : ¬ (d = 0 ∧ n < 3))
    (A : FiniteBorelDescendantStage PUnit.{1} n a b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ) (r : ℕ)
    (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ)) :
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
      (fun _ => d) (fun _ => True) (by intro z; simp) (A.reindex Subtype.val) x k =
      virtualBorelPushforward ℂ b (2 * r) A.orientation A.p
        (qToCHomology _ _ (stageEvaluationCycle A PUnit.unit k r hr))
        (externalCupProduct ℂ n A.pr x) := by
  classical
  have hdim (z : ↥(Finset.univ : Finset PUnit.{1})) :
      (stageCappedCycle (A.reindex Subtype.val) z k).1 = (r : ℤ) := hr
  rw [finiteBorelDescendantCoefficient_eq_sum_cycles _ _ _ _ _ _ _ _ hs (fun _ => (r : ℤ)) hdim]
  have hsum : ∀ F : ↥(Finset.univ : Finset PUnit.{1}) →
      DirectSum ℕ (fun j => ↥(Cohomology ℂ B j)),
      (∑ z, F z) = F ⟨PUnit.unit, Finset.mem_univ _⟩ := fun F => by simp
  rw [hsum, dite_eq_left (Int.natCast_nonneg r)]
  rfl

end HodgeAtoms
