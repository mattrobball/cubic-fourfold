module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.single_cycle.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_linearity
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.zero_class.api

public section

open AlgebraicTopology.Singular CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A decomposition of the evaluation cycle before insertions gives a sum of
descendant values with the insertions pulled back to the respective supports. -/
theorem bigJFixed_stage_sum
    {D : Type*} [Zero D] {n a b : ℕ} {Y B : TopCat}
    (d : D) (hs : ¬ (d = 0 ∧ n < 3))
    (A : FiniteBorelDescendantStage PUnit.{1} n a b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ) (r : ℕ)
    (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ))
    {ι : Type*} [Fintype ι] (W : ι → TopCat)
    (f : ∀ i, W i ⟶ TopCat.of (ComplexPoint A.P))
    (z : ∀ i, Homology ℂ (W i) (2 * r))
    (hz : qToCHomology _ _ (stageEvaluationCycle A PUnit.unit k r hr) =
      ∑ i, homologyMap ℂ (2 * r) (f i) (z i)) :
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
      (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val) x k =
      ∑ i, virtualBorelPushforward ℂ b (2 * r) A.orientation (f i ≫ A.p) (z i)
        (ordinaryCohomologyPullback ℂ (f i).hom (externalCupProduct ℂ n A.pr x)) := by
  classical
  let := A.hausdorff
  let := A.charts
  let := A.compact
  rw [finiteBorelDescendantCoefficient_eq_stageEvaluationCycle d hs A x k r hr, hz]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, virtualBorelPushforward_zero_class]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, virtualBorelPushforward_add_class,
      virtualBorelPushforward_homologyMap, ih]

end HodgeAtoms
