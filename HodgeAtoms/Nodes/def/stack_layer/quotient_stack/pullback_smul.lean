module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# The pulled-back action on a base change

For a group object `G` of `Over S` acting on `E` over `T` (through `π : E ⟶ T`) and `t : T' ⟶ T`,
the action of `G` on `E ×_T T'`. A piece of the quotient stack `[P/G]` on `Sch/S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The pulled-back `G`-action on `E ×_T T'` in `Over S`: on the first factor it is the action of
`G` on `E`, on the second factor the projection. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_smul"]
def pullbackSMul {S : AlgebraicGeometry.Scheme.{u}} {G T E T' : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) (t : T' ⟶ T) (h : γ[G, E] ≫ π = snd G E ≫ π) :
    G ⊗ pullback π t ⟶ pullback π t :=
  pullback.lift ((G ◁ pullback.fst π t) ≫ γ[G, E])
    (snd G (pullback π t) ≫ pullback.snd π t) (by
      calc ((G ◁ pullback.fst π t) ≫ γ[G, E]) ≫ π
          = (G ◁ pullback.fst π t) ≫ γ[G, E] ≫ π := by rw [Category.assoc]
        _ = (G ◁ pullback.fst π t) ≫ snd G E ≫ π := by rw [h]
        _ = (snd G (pullback π t) ≫ pullback.fst π t) ≫ π := by
            rw [← Category.assoc, whiskerLeft_snd]
        _ = snd G (pullback π t) ≫ pullback.fst π t ≫ π := by rw [Category.assoc]
        _ = snd G (pullback π t) ≫ pullback.snd π t ≫ t := by rw [pullback.condition]
        _ = (snd G (pullback π t) ≫ pullback.snd π t) ≫ t := by rw [Category.assoc])

end HodgeAtoms.Stack
