module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The identity comparison as a morphism of `[P/G]` over `T`: the projection `E ×_T T → E`. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_id_hom"]
def pullbackIdHom {G P : Over S} [GrpObj G] [ModObj G P] {T : Over S}
    (x : QuotientStackObj G P T) : pullbackObj (𝟙 T) x ⟶ x where
  u := pullback.fst x.π (𝟙 T)
  overT := by
    change pullback.fst x.π (𝟙 T) ≫ x.π = pullback.snd x.π (𝟙 T)
    simpa using pullback.condition (f := x.π) (g := 𝟙 T)
  commutes := rfl
  isIso := pullback_fst_iso_of_right_iso x.π (𝟙 T)
  equivariant := by
    let : ModObj G (pullback x.π (𝟙 T)) := pullbackModObj x.π (𝟙 T) x.isTorsor.actOver
    refine { smul_hom := ?_ }
    change pullbackSMul x.π (𝟙 T) x.isTorsor.actOver ≫ pullback.fst x.π (𝟙 T) = _
    exact pullback.lift_fst _ _ _

end HodgeAtoms.Stack.QuotientStack
