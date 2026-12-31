module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- A monoidal natural transformation `θ : P ⟶ P'` stays monoidal after conjugating by equalities
`T = P`, `T' = P'` of `Cat` 1-morphisms whose braided structures agree with those of `P`, `P'`. -/
@[blueprint "def.stack_layer.users.normal_cone.isMonoidal_eqToHom_conj"]
theorem isMonoidal_eqToHom_conj {X Y : Cat.{v', u'}} [iX : MonoidalCategory X]
    [iY : MonoidalCategory Y] [bX : BraidedCategory X] [bY : BraidedCategory Y]
    {T T' : X ⟶ Y} {P P' : X ⥤ Y} (hl : T = P.toCatHom) (hr : T' = P'.toCatHom)
    (iT : T.toFunctor.Braided) (iT' : T'.toFunctor.Braided) (iP : P.Braided) (iP' : P'.Braided)
    (h : HEq iT iP) (h' : HEq iT' iP') (θ : P ⟶ P')
    (hθ : letI := iP; letI := iP'; NatTrans.IsMonoidal θ) :
    letI := iT; letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫ θ.toCatHom₂ ≫ eqToHom hr.symm).toNatTrans := by
  subst hl hr
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq h'
  simpa using hθ

end HodgeAtoms.Stack
