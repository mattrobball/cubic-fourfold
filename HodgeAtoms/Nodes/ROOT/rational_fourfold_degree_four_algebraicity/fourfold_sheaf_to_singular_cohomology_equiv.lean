module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import TauCeti.AlgebraicTopology.Cohomology.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- The rational sheaf-to-singular cohomology comparison in degree `n`, followed by the inverse
of the Betti cochain comparison, as used by `FourfoldHodgeAlgebraic`. -/
@[blueprint "fourfold_sheaf_to_singular_cohomology_equiv"]
noncomputable def fourfoldSheafToSingularCohomologyEquiv
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] [Smooth X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U] (n : ℕ) :
    H^n(X; ℚ) ≃ₗ[ℚ]
      ↥((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) := by
  letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  let T := TopCat.of (ComplexPoint X)
  let cochainComparison := Classical.choose
    (private_decl% (betti_hc_cochain_comparison ℚ))
  let cohomologyComparison :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
      (cochainComparison T)
  exact (rationalCohomologyLinearEquivSingularCohomology X n).trans
    cohomologyComparison.toLinearEquiv.symm

end HodgeAtoms
