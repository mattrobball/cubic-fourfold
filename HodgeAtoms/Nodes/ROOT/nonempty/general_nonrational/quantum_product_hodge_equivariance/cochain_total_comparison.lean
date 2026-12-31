module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

@[expose] public section

open AlgebraicTopology CategoryTheory
open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

/-- The total rational comparison from the cochain model `⨁_k TQ_k` to the total rational
singular cohomology, degreewise the inverse of `cochainModelComparison`. Named once so that
statement elaboration does not unfold the homology machinery repeatedly. -/
@[blueprint "cochain_total_comparison"]
noncomputable def cochainTotalComparison (T : TopCat.{0}) :
    (DirectSum ℕ fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) ≃ₗ[ℚ]
      (⨁ n : ℕ, Singular.Cohomology ℚ T n) :=
  DirectSum.congrLinearEquiv fun k =>
    (cochainModelComparison ℚ T k).symm.toLinearEquiv

end HodgeAtoms
