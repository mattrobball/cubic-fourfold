module

public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import all HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Precomposition applies the base functor to the base object and preserves the fibre object. -/
theorem coGrothendieckPrecomp_obj {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat)
    (x : (K.op.toPseudofunctor.comp P).CoGrothendieck) :
    (coGrothendieckPrecomp K P).obj x = ⟨K.obj x.base, x.fiber⟩ := by
  rfl

/-- The functor induced by precomposition preserves the fibre component of a morphism. -/
theorem coGrothendieckPrecomp_map_fiber {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat)
    {x y : (K.op.toPseudofunctor.comp P).CoGrothendieck} (f : x ⟶ y) :
    ((coGrothendieckPrecomp K P).map f).fiber = f.fiber := by
  rfl

/-- The precomposition functor applies the base functor to the base arrow
and leaves the fibre arrow unchanged. -/
theorem coGrothendieckPrecomp_map {C D : Type*} [Category* C] [Category* D]
    (K : C ⥤ D) (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat)
    {x y : (K.op.toPseudofunctor.comp P).CoGrothendieck} (f : x ⟶ y) :
    (coGrothendieckPrecomp K P).map f =
      Pseudofunctor.CoGrothendieck.Hom.mk (K.map f.base) f.fiber := by
  rfl

end HodgeAtoms.Stack
