module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Grothendieck.TransportSection

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- In the Grothendieck category of the multiplicative monoids of a ring presheaf,
pure restriction has scalar label one. -/
@[blueprint "multiplicative_scalar_restriction_section"]
abbrev multiplicativeScalarRestrictionSection {C : Type*} [Category* C]
    (O : Cᵒᵖ ⥤ RingCat) :
    TauCeti.TransportSection
      (O ⋙ forget₂ RingCat SemiRingCat ⋙ forget₂ SemiRingCat MonCat ⋙ MonCat.toCat) where
  obj U := SingleObj.star (O.obj U)
  map {_ V} _ := (1 : O.obj V)
  map_id U := by
    rw [eqToHom_refl]
    exact (SingleObj.id_as_one (O.obj U) _).symm
  map_comp {_ _ W} _ _ := by
    simp only [MonCat.toCat, Functor.comp_obj, Functor.comp_map, eqToHom_refl, Category.id_comp,
      Functor.toCatHom_toFunctor, SingleObj.mapHom_apply_map, map_one]
    exact (mul_one (1 : O.obj W)).symm

end HodgeAtoms.Stack
