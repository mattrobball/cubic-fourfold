module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The fibre morphism given by base change of `u` along `T' → T`. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_hom"]
def pullbackHom {G P T T' : Over S} [GrpObj G] [ModObj G P]
    (t : T' ⟶ T) {x y : QuotientStackObj G P T} (f : x ⟶ y) :
    pullbackObj t x ⟶ pullbackObj t y where
  u := (pullback.map x.π t y.π t (f).u (𝟙 _) (𝟙 _)
      (by simpa using (f).overT.symm) (by simp))
  overT := pullback.lift_snd _ _ _
  commutes := by
    dsimp [pullbackObj]
    rw [pullback.lift_fst_assoc, Category.assoc, f.commutes]
  isIso := pullback.map_isIso x.π t y.π t f.u (𝟙 _) (𝟙 _)
    (by simpa using f.overT.symm) (by simp)
  equivariant := by
    let : ModObj G (pullback x.π t) := pullbackModObj x.π t x.isTorsor.actOver
    let : ModObj G (pullback y.π t) := pullbackModObj y.π t y.isTorsor.actOver
    let m := pullback.map x.π t y.π t f.u (𝟙 _) (𝟙 _) (by simpa using f.overT.symm) (by simp)
    let smulX := pullbackSMul x.π t x.isTorsor.actOver
    let smulY := pullbackSMul y.π t y.isTorsor.actOver
    have hXfst : smulX ≫ pullback.fst x.π t = (G ◁ pullback.fst x.π t) ≫ γ[G, x.E] :=
      pullback.lift_fst _ _ _
    have hXsnd : smulX ≫ pullback.snd x.π t = snd G (pullback x.π t) ≫ pullback.snd x.π t :=
      pullback.lift_snd _ _ _
    have hYfst : smulY ≫ pullback.fst y.π t = (G ◁ pullback.fst y.π t) ≫ γ[G, y.E] :=
      pullback.lift_fst _ _ _
    have hYsnd : smulY ≫ pullback.snd y.π t = snd G (pullback y.π t) ≫ pullback.snd y.π t :=
      pullback.lift_snd _ _ _
    have hmfst : m ≫ pullback.fst y.π t = pullback.fst x.π t ≫ f.u := pullback.lift_fst _ _ _
    have hmsnd : m ≫ pullback.snd y.π t = pullback.snd x.π t ≫ 𝟙 _ := pullback.lift_snd _ _ _
    have hf : γ[G, x.E] ≫ f.u = (G ◁ f.u) ≫ γ[G, y.E] := IsModHom.smul_hom
    refine { smul_hom := ?_ }
    change smulX ≫ m = (G ◁ m) ≫ smulY
    apply pullback.hom_ext
    · rw [Category.assoc, hmfst, ← Category.assoc, hXfst, Category.assoc, hf, Category.assoc, hYfst,
        ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, hmfst]
    · rw [Category.assoc, hmsnd, Category.comp_id, hXsnd, Category.assoc, hYsnd,
        whiskerLeft_snd_assoc, hmsnd, Category.comp_id]

end HodgeAtoms.Stack.QuotientStack
