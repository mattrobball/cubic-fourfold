module

public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import all HodgeAtoms.Nodes.«def».stack_layer.global_functions_map

public section

open CategoryTheory AlgebraicGeometry Opposite

universe w u

namespace HodgeAtoms.Stack

theorem globalFunctionsMap_apply_val {V' V : Scheme.{u}ᵒᵖ ⥤ Type w} (φ : V' ⟶ V)
    (s : globalFunctions V) (j : V'.Elements) :
    (globalFunctionsMap φ s).1 j = s.1 ((NatTrans.mapElements φ).obj j) := by
  unfold globalFunctionsMap; rfl

theorem globalFunctionsMap_id (V : Scheme.{u}ᵒᵖ ⥤ Type w) :
    globalFunctionsMap (𝟙 V) = RingHom.id (globalFunctions V) := by
  unfold globalFunctionsMap; rfl

theorem globalFunctionsMap_id_apply {V : Scheme.{u}ᵒᵖ ⥤ Type w} (s : globalFunctions V) :
    globalFunctionsMap (𝟙 V) s = s := by
  unfold globalFunctionsMap; rfl

theorem globalFunctionsMap_comp {V'' V' V : Scheme.{u}ᵒᵖ ⥤ Type w}
    (a : V'' ⟶ V') (b : V' ⟶ V) :
    (globalFunctionsMap a).comp (globalFunctionsMap b) = globalFunctionsMap (a ≫ b) := by
  unfold globalFunctionsMap; rfl

theorem globalFunctionsMap_comp_apply {V'' V' V : Scheme.{u}ᵒᵖ ⥤ Type w}
    (a : V'' ⟶ V') (b : V' ⟶ V) (s : globalFunctions V) :
    globalFunctionsMap a (globalFunctionsMap b s) = globalFunctionsMap (a ≫ b) s := by
  unfold globalFunctionsMap; rfl

end HodgeAtoms.Stack
