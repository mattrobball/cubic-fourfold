module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms.Stack

/-- A degreewise comparison on a single complex is its component
in the supporting degree, via the canonical single identifications. -/
@[blueprint "HodgeAtoms.Stack.degreewiseComparison_single"]
theorem degreewiseComparison_single
    {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    [Preadditive C] [Preadditive D] [Preadditive A] [Preadditive B]
    [HasZeroObject C] [HasZeroObject D] [HasZeroObject A] [HasZeroObject B]
    (U : C ⥤ A) [U.Additive] (V : D ⥤ B) [V.Additive]
    (G : A ⥤ B) [G.Additive] (F : C ⥤ D) [F.Additive]
    (b : U ⋙ G ⟶ F ⋙ V) (n : ℤ) (M : C) :
    let c := ComplexShape.up ℤ
    (b.mapHomologicalComplex c).app ((single C c n).obj M) ≫
        (V.mapHomologicalComplex c).map ((singleMapHomologicalComplex F c n).hom.app M) ≫
        (singleMapHomologicalComplex V c n).hom.app (F.obj M) =
      (G.mapHomologicalComplex c).map ((singleMapHomologicalComplex U c n).hom.app M) ≫
        (singleMapHomologicalComplex G c n).hom.app (U.obj M) ≫
        (single B c n).map (b.app M) := by
  intro c
  ext i
  by_cases h : i = n
  · subst i
    simpa [single_map_f_self] using congrArg
      (fun f => f ≫ (singleObjXSelf c n (V.obj (F.obj M))).inv)
      (b.naturality (singleObjXSelf c n M).hom).symm
  · exact (isZero_single_obj_X c n (V.obj (F.obj M)) i h).eq_of_tgt _ _

end HodgeAtoms.Stack
