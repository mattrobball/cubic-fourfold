module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

/-- Restrict a comparison on cochains to complexes concentrated in one degree. -/
@[blueprint "derived_single_cochain_comparison"]
def derivedSingleCochainComparison
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) (n : ℤ) (M : A) :
    L.obj ((DerivedCategory.singleFunctor A n).obj M) ⟶
      (DerivedCategory.singleFunctor B n).obj (F.obj M) :=
  L.map ((DerivedCategory.singleFunctorIsoCompQ A n).hom.app M) ≫
    α.app ((CochainComplex.singleFunctor A n).obj M) ≫
    DerivedCategory.Q.map ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) ≫
    (DerivedCategory.singleFunctorIsoCompQ B n).inv.app (F.obj M)

end HodgeAtoms
