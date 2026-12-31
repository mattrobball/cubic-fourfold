module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.NumberTheory.NumberField.Basic
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- The contravariant rational singular-cohomology isomorphism in degree `n` induced by an
isomorphism of schemes over `ℂ`, via the homeomorphism of complex points. -/
@[blueprint "fourfold_iso_singular_cohomology_equiv"]
noncomputable def fourfoldIsoSingularCohomologyEquiv
    (V W : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (e : V ≅ W) :
    ↥((TopCat.of (ComplexPoint W)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) ≃ₗ[ℚ]
    ↥((TopCat.of (ComplexPoint V)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) n) :=
  (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).mapIso
    (complexAnalytification.mapIso e).op |>.toLinearEquiv

end HodgeAtoms
