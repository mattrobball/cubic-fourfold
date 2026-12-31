module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Fibrewise evaluation of a strong-transformation isomorphism: at a test
scheme `L` and an object `z` of `F(L)`, an iso `α ≅ β` of strong transformations
`F ⟶ G` yields a nonempty type of isomorphisms `α(z) ≅ β(z)` in `G(L)`. -/
@[blueprint "strong_trans_iso_app_obj"]
theorem strongTrans_iso_app_obj {F G : SchPseudofunctor.{u}}
    {α β : F ⟶ G} (e : α ≅ β) {L : Scheme.{u}} (z : F.obj ⟨op L⟩) :
    Nonempty ((α.app ⟨op L⟩).toFunctor.obj z ≅ (β.app ⟨op L⟩).toFunctor.obj z) :=
  ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op L⟩)).app z⟩

end HodgeAtoms.Stack
