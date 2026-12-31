module
public import Mathlib.CategoryTheory.Functor.Category

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

variable {A B C D : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C] [Category.{1} D]
  {T : A ⥤ B} {P : B ⥤ D} {Q : A ⥤ C} {S : C ⥤ D}

/-- Transport a component of a map on slices across the comparison of restriction functors. -/
def chartOverComponent (α : T ⋙ P ≅ Q ⋙ S) (M : A) {N : C} (f : Q.obj M ⟶ N) :
    P.obj (T.obj M) ⟶ S.obj N :=
  α.hom.app M ≫ S.map f

/-- The transported component first compares pullbacks and then maps the slice morphism. -/
theorem chartOverComponent_eq (α : T ⋙ P ≅ Q ⋙ S) (M : A) {N : C} (f : Q.obj M ⟶ N) :
    chartOverComponent α M f = α.hom.app M ≫ S.map f := by
  unfold chartOverComponent
  rfl

end HodgeAtoms.Stack.CotangentLocal
