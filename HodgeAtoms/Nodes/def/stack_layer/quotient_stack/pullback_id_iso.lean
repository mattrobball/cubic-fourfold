module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_id_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The identity isomorphism `(𝟙 T)^* ≅ 𝟭` on `[P/G](T)`, given on carriers by
`pullback.fst` along the identity. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_id_iso"]
def pullbackIdIso {G P : Over S} [GrpObj G] [ModObj G P] (T : Over S) :
    pullbackFunctor (𝟙 T) ≅ 𝟭 (QuotientStackObj G P T) :=
  NatIso.ofComponents
    (fun x =>
      let F := pullbackIdHom x
      { hom := F
        inv := Groupoid.inv F
        hom_inv_id := Groupoid.comp_inv F
        inv_hom_id := Groupoid.inv_comp F })
    (fun _ => QuotientStackHom.ext (pullback.lift_fst _ _ _))

end HodgeAtoms.Stack.QuotientStack
