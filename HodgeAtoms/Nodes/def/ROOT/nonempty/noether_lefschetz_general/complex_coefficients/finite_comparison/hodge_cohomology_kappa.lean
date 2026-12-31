module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The finite scalar-extension comparison (kappa) from the complex scalar extension of
HodgeConjecture rational singular cohomology to Tau Ceti unlifted complex singular cohomology:
transport along `cochainModelComparison ℚ`, conjugate by the ULift comparisons, and use the
finite-dimensional rational-to-complex coefficient equivalence. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.hodge_cohomology_kappa"]
noncomputable def hodgeRationalTensorComplexEquiv (T : TopCat.{0}) (m : ℕ)
    (hfin : ∀ k : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology k)) :
    (ℂ ⊗[ℚ] AlgebraicTopology.Singular.Cohomology ℚ T m) ≃ₗ[ℂ]
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m :=
  let eQ := (cochainModelComparison ℚ T m).toLinearEquiv
  let unliftQ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) m).mapIso
      (singularCochainULiftIso ℚ T).1).toLinearEquiv
  let unliftC :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) m).mapIso
      (singularCochainULiftIso ℂ T).1).toLinearEquiv
  let betaE := (finiteComparison_rationalToComplexCoefficients ↥T hfin m).1.choose
  (((eQ.baseChange ℚ ℂ _ _).trans (unliftQ.symm.baseChange ℚ ℂ _ _)).trans betaE).trans
    unliftC

end HodgeAtoms
