module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.negative_dimension

public section

open AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- Restriction of the numerical sum reduces to singleton comparisons with
nonnegative capped dimension at the smaller stage. -/
theorem finiteBorelDescendantCoefficient_restrict_of_singletons
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y Y' B B' : TopCat} {s t : ℕ}
    (A : FiniteBorelDescendantStage classes n s (2 * s) Y B)
    (A' : FiniteBorelDescendantStage classes n t (2 * t) Y' B')
    (hv : ∀ c, A'.v c = A.v c) (i : B ⟶ B')
    (x : Fin n → DirectSum ℕ (fun j => ↥(Y.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)))
    (x' : Fin n → DirectSum ℕ (fun j => ↥(Y'.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)))
    (k : Fin n → ℕ) {q : ℕ} (hq : q ≤ 2 * s)
    (compare : ∀ c : classes, (∑ j, (k j : ℤ)) ≤ A.v c + s →
      cohomologyMap ℂ q i
        (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro z; simp)
          (A'.reindex (fun _ => c)) x' k q) =
        finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro z; simp)
          (A.reindex (fun _ => c)) x k q) :
    cohomologyMap ℂ q i (finiteBorelDescendantCoefficient d classes numerical represented
      support A' x' k q) =
      finiteBorelDescendantCoefficient d classes numerical represented support A x k q := by
  classical
  rw [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex,
    finiteBorelDescendantCoefficient_eq_sum_singleton_reindex, DirectSum.sum_apply,
    DirectSum.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (∑ j, (k j : ℤ)) ≤ A.v c + s
  · exact compare c hc
  rw [finiteBorelDescendantCoefficient_of_negative_virtual_dimension _ _ _ _ _ _ _ _ _ hq,
    finiteBorelDescendantCoefficient_of_negative_virtual_dimension _ _ _ _ _ _ _ _ _ hq,
    map_zero]
  all_goals
    intro z
    rw [FiniteBorelDescendantStage.reindex_v]
    first | exact lt_of_not_ge hc | rw [hv]; exact lt_of_not_ge hc

end HodgeAtoms
