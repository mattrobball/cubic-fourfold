module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_smul

/-!
# The pulled-back module structure on a base change

For a group object `G` of `Over S` acting on `E` over `T` and `t : T' ⟶ T`, the `G`-module object
structure on `E ×_T T'` given by `pullbackSMul`. A piece of the quotient stack `[P/G]` on `Sch/S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- The `G`-module object structure on `E ×_T T'` whose action is `pullbackSMul π t h`; its unit
and associativity laws follow from those of the action on `E`. -/
@[instance_reducible, blueprint "def.stack_layer.quotient_stack.pullback_mod"]
def pullbackModObj {S : AlgebraicGeometry.Scheme.{u}} {G T E T' : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) (t : T' ⟶ T) (h : γ[G, E] ≫ π = snd G E ≫ π) :
    ModObj G (pullback π t) where
  smul := pullbackSMul π t h
  one_smul := by
    have hs : pullbackSMul π t h ≫ pullback.snd π t =
        snd G (pullback π t) ≫ pullback.snd π t := pullback.lift_snd _ _ _
    have hf : pullbackSMul π t h ≫ pullback.fst π t = (G ◁ pullback.fst π t) ≫ γ[G, E] :=
      pullback.lift_fst _ _ _
    have h1 : η[G] ▷ E ≫ γ[G, E] = (λ_ E).hom := ModObj.one_smul E
    have key : (η[G] ▷ pullback π t) ≫ pullbackSMul π t h = (λ_ (pullback π t)).hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, hf, ← whisker_exchange_assoc, h1]
        simp
      · rw [Category.assoc, hs, whiskerRight_snd_assoc, leftUnitor_hom]
    exact key
  mul_smul := by
    have hs : pullbackSMul π t h ≫ pullback.snd π t =
        snd G (pullback π t) ≫ pullback.snd π t := pullback.lift_snd _ _ _
    have hf : pullbackSMul π t h ≫ pullback.fst π t = (G ◁ pullback.fst π t) ≫ γ[G, E] :=
      pullback.lift_fst _ _ _
    have h2 : μ[G] ▷ E ≫ γ[G, E] = (α_ G G E).hom ≫ G ◁ γ[G, E] ≫ γ[G, E] := ModObj.mul_smul E
    have key : (μ[G] ▷ pullback π t) ≫ pullbackSMul π t h =
        (α_ G G (pullback π t)).hom ≫ G ◁ pullbackSMul π t h ≫ pullbackSMul π t h := by
      apply pullback.hom_ext
      · simp only [Category.assoc, hf]
        rw [← whisker_exchange_assoc, h2, ← whiskerLeft_comp_assoc, hf]
        simp
      · simp only [Category.assoc, hs]
        rw [whiskerRight_snd_assoc, whiskerLeft_snd_assoc, hs]
        simp
    exact key

end HodgeAtoms.Stack
