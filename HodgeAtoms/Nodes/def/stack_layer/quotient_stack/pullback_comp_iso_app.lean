module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_inv

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The composition comparison as an isomorphism of fibre objects. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_comp_iso_app"]
def pullbackCompIsoApp {G P U W V : Over S} [GrpObj G] [ModObj G P]
    (a : V ⟶ W) (b : W ⟶ U) (x : QuotientStackObj G P U) :
    pullbackObj (a ≫ b) x ≅ pullbackObj a (pullbackObj b x) where
  hom := pullbackCompHom a b x
  inv := pullbackCompInv a b x
  hom_inv_id := QuotientStackHom.ext (Iso.inv_hom_id (pullbackLeftPullbackSndIso x.π b a))
  inv_hom_id := QuotientStackHom.ext (Iso.hom_inv_id (pullbackLeftPullbackSndIso x.π b a))

end HodgeAtoms.Stack.QuotientStack
