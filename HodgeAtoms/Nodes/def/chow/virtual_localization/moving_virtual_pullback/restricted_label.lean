module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Computing the restriction of a quotient transformation at an identity label. -/
theorem restrictedLabel_obj {S : Scheme.{u}} (G : Grp (Over S))
    (F : FppfSliceStack S) (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (q : (trivialCoherentAction (yonedaGrp.obj G) F.val).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.comp Z)
    (U : Over S) (x : F.val.obj ⟨op U⟩) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let j : F.val ⟶ Z := A.restrict ▸ identityLabelProjection G Z ▸ J.whiskerLeft q
    (j.app ⟨op U⟩).toFunctor.obj x = (q.app (J.obj ⟨op U⟩)).toFunctor.obj x := by
  have aux : ∀ {P P' R R' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (e : P = P') (f : R = R') (a : P ⟶ R)
      (y : P.obj ⟨op U⟩) (y' : P'.obj ⟨op U⟩), HEq y y' →
      HEq (((e ▸ f ▸ a : P' ⟶ R').app ⟨op U⟩).toFunctor.obj y')
        ((a.app ⟨op U⟩).toFunctor.obj y) := by
    intro P P' R R' e f a y y' h
    subst P' R'
    cases eq_of_heq h
    rfl
  intro A J j
  exact eq_of_heq (aux A.restrict (identityLabelProjection G Z) (J.whiskerLeft q) x x HEq.rfl)

end HodgeAtoms.Stack
