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




/-- The components of the composition isomorphism of the 2-fibre product at an object
`(x, y, e)` are the composition isomorphisms of `F` at `x` and of `H` at `y`. -/
@[simp]
theorem twoFibreProductMapComp_app {b₀ b₁ b₂ : Cᵒᵖ} (u : b₀ ⟶ b₁) (v : b₁ ⟶ b₂)
    (x : CategoricalPullback (f.app ⟨b₀⟩).toFunctor (g.app ⟨b₀⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.mapCompIso.{w, v} f g u v (u ≫ v) rfl).hom.app x).fst =
        (F.mapComp u.toLoc v.toLoc).hom.toNatTrans.app x.fst ∧
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{w, v} f g u v (u ≫ v) rfl).hom.app x).snd =
        (H.mapComp u.toLoc v.toLoc).hom.toNatTrans.app x.snd ∧
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{w, v} f g u v (u ≫ v) rfl).inv.app x).fst =
        (F.mapComp u.toLoc v.toLoc).inv.toNatTrans.app x.fst ∧
      ((TauCeti.Stack.twoFiberProduct.mapCompIso.{w, v} f g u v (u ≫ v) rfl).inv.app x).snd =
        (H.mapComp u.toLoc v.toLoc).inv.toNatTrans.app x.snd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Pseudofunctor.mapComp'_eq_mapComp] <;> rfl

end

end HodgeAtoms.Stack
