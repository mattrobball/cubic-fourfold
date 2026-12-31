module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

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

/-- The unit isomorphism of the 2-fibre product: the restriction along an identity is isomorphic
to the identity functor, componentwise by the unit isomorphisms of `F` and `H`. -/
abbrev twoFibreProductMapId (b : Cᵒᵖ) : TauCeti.Stack.twoFiberProduct.map.{w, v} f g (𝟙 b) ≅ 𝟭 _ :=
  TauCeti.Stack.twoFiberProduct.mapIdIso.{w, v} f g b




end

end HodgeAtoms.Stack
