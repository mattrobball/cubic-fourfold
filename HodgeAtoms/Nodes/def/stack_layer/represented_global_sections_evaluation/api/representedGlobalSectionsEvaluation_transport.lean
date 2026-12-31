module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms.Stack

/-- Pullback of the inverse evaluation along `h : V ⟶ U` is inverse evaluation of `h.appTop`. -/
theorem representedGlobalSectionsEvaluation_transport (U V : Scheme.{u})
    (h : V ⟶ U) (s : Γ(U, ⊤)) :
    globalFunctionsMap (yoneda.map h)
        ((representedGlobalSectionsEvaluation U).symm s) =
      (representedGlobalSectionsEvaluation V).symm (h.appTop s) := by
  apply Subtype.ext
  funext j
  rw [globalFunctionsMap_apply_val]
  change (j.val ≫ h).appTop s = j.val.appTop (h.appTop s)
  rw [Scheme.Hom.comp_appTop]
  rfl

end HodgeAtoms.Stack
