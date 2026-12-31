module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId

/-!
# Unit and composition isomorphisms of 2-fibre products of category-valued pseudofunctors

The 2-fibre product is TauCeti's `TauCeti.Stack.twoFiberProduct`. This file records the
transformation of cospans behind its restriction functors, and the components of its unit and
composition isomorphisms.

For pseudofunctors `F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` on any category `C` and strong
transformations `f : F ⟶ G`, `g : H ⟶ G`, the pseudofunctor `F ×_G H` whose fibre over `T` is
Mathlib's categorical pullback (iso-comma category) `F(T) ×_{G(T)} H(T)` of `f_T` and `g_T`:
objects `(x, y, e)` with `e : f_T(x) ≅ g_T(y)`. On schemes with values in `Cat.{u, u + 1}` this is
a `TauCeti.AlgebraicGeometry.SchPseudofunctor`.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
  (f : F ⟶ G) (g : H ⟶ G)


section

variable {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max w v}} (f : F ⟶ G) (g : H ⟶ G)



/-- The components of the unit isomorphism of the 2-fibre product at an object `(x, y, e)` are
the unit isomorphisms of `F` at `x` and of `H` at `y`. -/
@[simp]
theorem twoFibreProductMapId_app (b : Cᵒᵖ)
    (x : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor) :
    ((twoFibreProductMapId f g b).hom.app x).fst = (F.mapId ⟨b⟩).hom.toNatTrans.app x.fst ∧
      ((twoFibreProductMapId f g b).hom.app x).snd = (H.mapId ⟨b⟩).hom.toNatTrans.app x.snd ∧
      ((twoFibreProductMapId f g b).inv.app x).fst = (F.mapId ⟨b⟩).inv.toNatTrans.app x.fst ∧
      ((twoFibreProductMapId f g b).inv.app x).snd = (H.mapId ⟨b⟩).inv.toNatTrans.app x.snd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Pseudofunctor.mapId'_eq_mapId] <;> rfl


end

end HodgeAtoms.Stack
