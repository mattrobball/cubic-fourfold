module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Category.ModuleCat.Injective
import TauCeti.Algebra.Module.Injective.DivisionRing

public section

universe u

namespace HodgeAtoms

/-- Over a field, finite singular cohomology in one degree gives finite projective singular
homology in that degree. -/
@[blueprint "finite_homology_of_finite_cohomology"]
theorem finiteProjectiveHomology_of_finiteCohomology {k : Type u} [Field k]
    (X : TopCat.{u}) (n : ℕ)
    [Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)] :
    Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).obj X) ∧
      CategoryTheory.Projective (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X) := by
  haveI : CategoryTheory.Injective (ModuleCat.of k k) :=
    Module.injective_object_of_injective_module k k
  have hbij : Function.Bijective (X.singularKronecker (R := ModuleCat.of k k)
      (M := ModuleCat.of k k) k n) :=
    TopCat.singularKronecker_bijective X k n
  let e := (LinearEquiv.ofBijective (X.singularKronecker (R := ModuleCat.of k k)
      (M := ModuleCat.of k k) k n) hbij).trans ModuleCat.homLinearEquiv
  haveI : Module.Finite k (Module.Dual k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).obj X)) :=
    (Module.Finite.equiv_iff e).mp inferInstance
  have hinj : Function.Injective (Module.Dual.eval k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).obj X)) :=
    (Module.Basis.ofVectorSpace k _).eval_injective
  have hfin : Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X) :=
    Module.Finite.of_injective _ hinj
  exact ⟨hfin, ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k _)⟩

end HodgeAtoms
