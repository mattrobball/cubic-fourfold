module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Base change of an object of `[P/G](T)` along `T' → T`. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_object"]
def pullbackObj {G P T T' : Over S} [GrpObj G] [ModObj G P] (t : T' ⟶ T)
    (x : QuotientStackObj G P T) : QuotientStackObj G P T' where
  E := pullback x.π t
  π := pullback.snd x.π t
  act := pullbackModObj x.π t x.isTorsor.actOver
  isTorsor := (pullback_isFppfGTorsor t x).1
  eps := pullback.fst x.π t ≫ x.eps
  isEquivariant := (pullback_isFppfGTorsor t x).2

end HodgeAtoms.Stack.QuotientStack
