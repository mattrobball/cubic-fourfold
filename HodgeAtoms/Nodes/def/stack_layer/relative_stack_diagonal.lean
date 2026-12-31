module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public noncomputable section

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w vc uc

/-- The diagonal into the 2-fibre product over a common target, given by the two
identity maps and their identity comparison over the target. -/
@[blueprint "relative_stack_diagonal"]
def relativeStackDiagonal {C : Type uc} [Category.{vc} C]
    {X Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}} (f : X ⟶ Y) :
    X ⟶ TauCeti.Stack.twoFiberProduct f f :=
  Classical.choose
    ((twoFibreProduct_universal f f X).1 (𝟙 X) (𝟙 X) (Iso.refl _))

end HodgeAtoms.Stack
