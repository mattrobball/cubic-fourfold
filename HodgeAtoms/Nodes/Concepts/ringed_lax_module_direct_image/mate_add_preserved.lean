module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Grp

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

namespace HodgeAtoms.Stack

/-- A monoidal natural transformation between finite-product-preserving functors
carries the transported internal addition on the source functor's values to the
transported internal addition on the target functor's values. -/
theorem mateAddPreserved {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) [α.IsMonoidal]
    {X : C} [AddGrpObj X] :
    F.addGrpObjObj.toAddMonObj.add ≫ α.app X =
      (α.app X ⊗ₘ α.app X) ≫ G.addGrpObjObj.toAddMonObj.add := by
  have hF : F.addGrpObjObj.toAddMonObj.add =
      μ F X X ≫ F.map (AddMonObj.add (X := X)) := rfl
  have hG : G.addGrpObjObj.toAddMonObj.add =
      μ G X X ≫ G.map (AddMonObj.add (X := X)) := rfl
  rw [hF, hG, Category.assoc, α.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor,
    Category.assoc]

end HodgeAtoms.Stack
