module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.grothendieck_modification
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.grothendieck_modification

public noncomputable section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u₁ v₁ u₂ v₂

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Category.{v₁} B]
  {P Q : LocallyDiscrete B ⥤ᵖ Cat.{v₂, u₂}} {α β : P ⟶ Q}

/-- The components of `grothendieckMapIso` lie over identity morphisms. -/
theorem grothendieckMapIso_hom_app_base (e : α ≅ β)
    (x : Pseudofunctor.Grothendieck P) :
    ((grothendieckMapIso e).hom.app x).base = 𝟙 x.base := by
  rfl

/-- The inverse components of `grothendieckMapIso` lie over identity morphisms. -/
theorem grothendieckMapIso_inv_app_base (e : α ≅ β)
    (x : Pseudofunctor.Grothendieck P) :
    ((grothendieckMapIso e).inv.app x).base = 𝟙 x.base := by
  rfl

end HodgeAtoms.Stack
