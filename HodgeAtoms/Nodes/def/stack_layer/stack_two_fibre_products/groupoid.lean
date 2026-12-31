module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

/-- If the fibre categories of `F` and `H` are groupoids, then so are the fibre categories of the
2-fibre product `F ×_G H` of any `f : F ⟶ G` and `g : H ⟶ G` (no condition on `G`). -/
@[blueprint "def.stack_layer.stack_two_fibre_products.groupoid"]
theorem twoFibreProduct_isGroupoid {C : Type u₁} [Category.{v₁} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (f : F ⟶ G) (g : H ⟶ G)
    (hF : ∀ T : C, IsGroupoid (F.obj ⟨op T⟩)) (hH : ∀ T : C, IsGroupoid (H.obj ⟨op T⟩))
    (T : C) : IsGroupoid ((TauCeti.Stack.twoFiberProduct f g).obj ⟨op T⟩) := by
  refine ⟨fun {x y} k => ?_⟩
  have h1 : IsIso k.fst := (hF T).all_isIso _
  have h2 : IsIso k.snd := (hH T).all_isIso _
  exact (CategoricalPullback.isIso_iff _ _ k).mpr ⟨h1, h2⟩

end HodgeAtoms.Stack
