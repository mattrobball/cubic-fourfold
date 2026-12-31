module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

namespace HodgeAtoms.Stack

universe w₁ w₂

/-- The single comparison for an exact functor, in arbitrary degree. -/
@[blueprint "HodgeAtoms.Stack.mapDerivedCategorySingle_hom_eq_factors"]
theorem mapDerivedCategorySingle_hom_eq_factors
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (M : A) :
    (F.mapDerivedCategorySingleFunctor n).hom.app M =
      F.mapDerivedCategoryFactors.hom.app ((single A (ComplexShape.up ℤ) n).obj M) ≫
        DerivedCategory.Q.map ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) := by
  simp [mapDerivedCategorySingleFunctor, CochainComplex.singleFunctor,
    DerivedCategory.singleFunctorIsoCompQ]

end HodgeAtoms.Stack
