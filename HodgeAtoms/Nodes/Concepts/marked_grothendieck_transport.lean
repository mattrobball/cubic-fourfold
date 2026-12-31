module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- The component of a lifted functor on a base arrow, with its endpoints
transported to the fibres of the specified projection. -/
@[blueprint "marked_grothendieck_transport"]
def markedGrothendieckTransport {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {A : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    (L : D ⥤ A.Grothendieck) (b : D ⥤ C)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = b) {x y : D} (w : x ⟶ y) :
    let mark (d : D) := congrArg (fun c : C => A.obj ⟨c⟩) (Functor.congr_obj h d)
    (A.map (b.map w).toLoc).toFunctor.obj ((eqToHom (mark x)).toFunctor.obj (L.obj x).fiber) ⟶
      (eqToHom (mark y)).toFunctor.obj (L.obj y).fiber := by
  subst b
  exact (L.map w).fiber

end HodgeAtoms
