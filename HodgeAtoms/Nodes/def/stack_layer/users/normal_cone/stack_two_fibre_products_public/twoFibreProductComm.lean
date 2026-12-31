module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# Projections and universal property of the 2-fibre product of pseudofunctors

For pseudofunctors `F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` on any category `C` and strong
transformations `f : F ⟶ G`, `g : H ⟶ G`, the projections `F ×_G H ⟶ F` and `F ×_G H ⟶ H` of
the 2-fibre product `TauCeti.Stack.twoFiberProduct f g` (fibres: Mathlib's categorical pullbacks), the
invertible modification `π_F ≫ f ≅ π_H ≫ g`, the 2-universal property, and rebracketing and
exchange of iterated 2-fibre products.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite

universe v w v₁ u₁

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

section

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G)

set_option backward.isDefEq.respectTransparency false in
/-- The invertible modification `π_F ≫ f ≅ π_H ≫ g` of the 2-fibre product, with component at an
object `(x, y, e)` over `T` the structure isomorphism `e : f_T(x) ≅ g_T(y)`. -/
@[blueprint "def.stack_layer.users.normal_cone.stack_two_fibre_products.commutation_modification"]
def twoFibreProductComm : TauCeti.Stack.twoFiberProduct.fst f g ≫ f ≅ TauCeti.Stack.twoFiberProduct.snd f g ≫ g :=
  TauCeti.Stack.twoFiberProduct.iso f g



end

end HodgeAtoms.Stack
