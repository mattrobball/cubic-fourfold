module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open scoped BigOperators

namespace HodgeAtoms

/-- Decompose the stage integral by represented class, keeping the numerical
degree in the unstable convention even when only one class is being integrated. -/
@[blueprint "finite_borel_descendant_sum_over_classes"]
theorem finiteBorelDescendantSumOverClasses {D β : Type*} [Zero D]
    {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(Y.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (k : Fin n → ℕ) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage insertions k =
      ∑ c : classes, let one : Finset PUnit.{1} := Finset.univ
        finiteBorelDescendantCoefficient d one (fun _ => d) (fun _ => True) (by intro z; simp [one])
          (stage.reindex (fun _ : one => c)) insertions k := by
  exact finiteBorelDescendantCoefficient_eq_sum_singleton_reindex d classes numerical
    represented support stage insertions k

end HodgeAtoms
