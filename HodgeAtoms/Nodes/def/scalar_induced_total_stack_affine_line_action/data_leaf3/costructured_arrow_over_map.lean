module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

public section

universe uA vA uB vB uC vC

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Given functors `pA : A ⥤ C`, `pB : B ⥤ C`, `F : A ⥤ B` satisfying `F ⋙ pB = pA`, and an
object `q : C`, the induced functor `CostructuredArrow pA q ⥤ CostructuredArrow pB q` on slice
categories over `q`. -/
@[blueprint "costructured_arrow_over_map"]
def costructuredArrowOverMap {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    {pA : A ⥤ C} {pB : B ⥤ C} (F : A ⥤ B) (h : F ⋙ pB = pA) (q : C) :
    CostructuredArrow pA q ⥤ CostructuredArrow pB q :=
  CostructuredArrow.map₂ (F := F) (G := 𝟭 C)
    (eqToHom (Eq.trans h (Eq.symm (Functor.comp_id pA)))) (𝟙 q)

end HodgeAtoms.Stack
