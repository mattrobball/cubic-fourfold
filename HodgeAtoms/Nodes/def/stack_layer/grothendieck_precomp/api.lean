module

public import HodgeAtoms.Nodes.def.stack_layer.grothendieck_precomp
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_precomp

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Precomposition applies the base functor to the base object and preserves the fibre object. -/
theorem grothendieckPrecomp_obj {C D : Type*} [Category* C] [Category* D]
    (K : D ⥤ C) (F : LocallyDiscrete C ⥤ᵖ Cat)
    (x : (K.toPseudofunctor.comp F).Grothendieck) :
    (grothendieckPrecomp K F).obj x = ⟨K.obj x.base, x.fiber⟩ := by
  rfl

/-- The precomposition functor applies the base functor to the base arrow
and leaves the fibre arrow unchanged. -/
theorem grothendieckPrecomp_map {C D : Type*} [Category* C] [Category* D]
    (K : D ⥤ C) (F : LocallyDiscrete C ⥤ᵖ Cat)
    {x y : (K.toPseudofunctor.comp F).Grothendieck} (f : x ⟶ y) :
    (grothendieckPrecomp K F).map f =
      Pseudofunctor.Grothendieck.Hom.mk (K.map f.base) f.fiber := rfl

end HodgeAtoms.Stack
