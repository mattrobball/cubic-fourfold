module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.DirectSum.Module
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.TopologicalSimplex
@[expose] public section
open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms





/-- Evaluate a singular cohomology class with coefficients in `K` on a rational
singular homology class by extending the homology coefficients along `ℚ → K`. -/
noncomputable def mixedKroneckerPairing
    (K : Type) [CommRing K] [Algebra ℚ K] (T : TopCat.{0}) (n : ℕ) :
    T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n →ₗ[K]
      (Homology ℚ T n →ₗ[ℚ] K) := by
  let F := ModuleCat.restrictScalars (algebraMap ℚ K)
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of K K) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ K) _ _
      { toFun := algebraMap ℚ K
        map_add' := (algebraMap ℚ K).map_add
        map_smul' := (algebraMap ℚ K).map_mul }
  let chainMap : SingularChainComplex ℚ T ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex K T) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app (TopCat.toSSet.obj T)
  let extend : Homology ℚ T n ⟶ F.obj (Homology K T n) :=
    HomologicalComplex.homologyMap chainMap n ≫
      (((SingularChainComplex K T).sc n).mapHomologyIso F).hom
  let evaluate := T.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K n
  exact
    { toFun := fun a =>
        { toFun := fun z => (evaluate a).hom (extend.hom z)
          map_add' := by
            intro x y
            dsimp only
            rw [map_add]
            exact map_add (evaluate a).hom _ _
          map_smul' := by
            intro r z
            dsimp only
            rw [RingHom.id_apply, Algebra.smul_def r]
            exact map_smul ((F.map (evaluate a)).hom.comp extend.hom) r z }
      map_add' := by
        intro a b
        ext z
        change (evaluate (a + b)).hom (extend.hom z) =
          (evaluate a).hom (extend.hom z) + (evaluate b).hom (extend.hom z)
        rw [map_add]
        rfl
      map_smul' := fun c a => LinearMap.ext fun z => by
        change (evaluate (c • a)).hom (extend.hom z) = c * (evaluate a).hom (extend.hom z)
        rw [map_smul]
        rfl }


end HodgeAtoms
