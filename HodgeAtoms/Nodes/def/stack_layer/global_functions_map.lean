module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe w u

namespace HodgeAtoms.Stack

/-- Pullback of global functions along a morphism of presheaves `φ : V' ⟶ V` on schemes:
`(φ^* s)_{(T, x)} = s_{(T, φ_T x)}`, a ring homomorphism `Γ(V, O_V) →+* Γ(V', O_{V'})`. -/
@[blueprint "def.stack_layer.global_functions_map"]
def globalFunctionsMap {V' V : Scheme.{u}ᵒᵖ ⥤ Type w} (φ : V' ⟶ V) :
    globalFunctions V →+* globalFunctions V' where
  toFun s := ⟨fun j => s.1 ((NatTrans.mapElements φ).obj j),
    fun {_ _} f => s.2 ((NatTrans.mapElements φ).map f)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end HodgeAtoms.Stack
