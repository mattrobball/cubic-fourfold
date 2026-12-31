module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open scoped BigOperators

namespace HodgeAtoms

/-- The finite-stage descendant coefficient at a finset of classes is the sum,
over those classes, of the singleton coefficients of the reindexed stages. The
unstable convention (`d = 0`, fewer than three markings) is the same on both
sides, and in the stable case each singleton sum has its one term, which is the
corresponding summand of the original coefficient. -/
theorem finiteBorelDescendantCoefficient_eq_sum_singleton_reindex
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(Y.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (k : Fin n → ℕ) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage insertions k =
      ∑ c : classes, finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
        (fun _ => d) (fun _ => True) (by intro z; simp)
        (stage.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => c)) insertions k := by
  classical
  unfold finiteBorelDescendantCoefficient
  by_cases h : d = 0 ∧ n < 3
  · simp [h]
  · rw [ite_eq_right h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ite_eq_right h]
    have hsum : ∀ F : ↥(Finset.univ : Finset PUnit.{1}) →
        DirectSum ℕ (fun j => ↥(Cohomology ℂ B j)),
        (∑ x, F x) = F ⟨PUnit.unit, Finset.mem_univ _⟩ := fun F => by simp
    rw [hsum]
    rfl

end HodgeAtoms
