module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_mapTwo_app

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The functor on covariant Grothendieck constructions induced by
precomposition along a base functor. An `abbrev` so that importers can
unfold `obj` and `map` by defeq without any `@[expose]`. -/
@[blueprint "grothendieck_precomp"]
abbrev grothendieckPrecomp {C D : Type*} [Category* C] [Category* D]
    (K : D ⥤ C) (F : LocallyDiscrete C ⥤ᵖ Cat) :
    (K.toPseudofunctor.comp F).Grothendieck ⥤ F.Grothendieck where
  obj x := ⟨K.obj x.base, x.fiber⟩
  map f := ⟨K.map f.base, f.fiber⟩
  map_id x := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (K.map_id _) ?_
    simp [grothendieckPrecomp_mapTwo_app_eq_eqToHom]
    rfl
  map_comp f g := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (K.map_comp _ _) ?_
    simp [grothendieckPrecomp_mapTwo_app_eq_eqToHom]
    rfl

end HodgeAtoms.Stack
