module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_object

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- For `a : V ⟶ W`, `b : W ⟶ U` in `Over S` and an object `x` of `[P/G]` over `U`, the canonical
isomorphism `(E ×_U W) ×_W V ≅ E ×_U V` and its inverse are `G`-equivariant for the pulled-back
actions. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_comp_equivariant"]
theorem pullback_comp_iso_equivariant {G P U W V : Over S} [GrpObj G] [ModObj G P]
    (a : V ⟶ W) (b : W ⟶ U) (x : QuotientStackObj G P U) :
    letI : ModObj G (pullback x.π (a ≫ b)) := (pullbackObj (a ≫ b) x).act
    letI : ModObj G (pullback (pullback.snd x.π b) a) :=
      (pullbackObj a (pullbackObj b x)).act
    IsModHom G (pullbackLeftPullbackSndIso x.π b a).inv ∧
      IsModHom G (pullbackLeftPullbackSndIso x.π b a).hom := by
  let : ModObj G (pullback x.π (a ≫ b)) := (pullbackObj (a ≫ b) x).act
  let : ModObj G (pullback x.π b) := (pullbackObj b x).act
  let : ModObj G (pullback (pullback.snd x.π b) a) := (pullbackObj a (pullbackObj b x)).act
  let iso := pullbackLeftPullbackSndIso x.π b a
  let smulA := pullbackSMul x.π (a ≫ b) x.isTorsor.actOver
  let smulB := pullbackSMul x.π b x.isTorsor.actOver
  let smulC := pullbackSMul (pullback.snd x.π b) a (pullbackObj b x).isTorsor.actOver
  have hAfst : smulA ≫ pullback.fst x.π (a ≫ b) =
      (G ◁ pullback.fst x.π (a ≫ b)) ≫ γ[G, x.E] := by
    exact pullback.lift_fst _ _ _
  have hAsnd : smulA ≫ pullback.snd x.π (a ≫ b) =
      snd G (pullback x.π (a ≫ b)) ≫ pullback.snd x.π (a ≫ b) := by
    exact pullback.lift_snd _ _ _
  have hAsnd_assoc {Z : Over S} (k : V ⟶ Z) :
      smulA ≫ pullback.snd x.π (a ≫ b) ≫ k =
        snd G (pullback x.π (a ≫ b)) ≫ pullback.snd x.π (a ≫ b) ≫ k := by
    rw [← Category.assoc, hAsnd, Category.assoc]
  have hBfst : smulB ≫ pullback.fst x.π b =
      (G ◁ pullback.fst x.π b) ≫ γ[G, x.E] := by
    exact pullback.lift_fst _ _ _
  have hBsnd : smulB ≫ pullback.snd x.π b =
      snd G (pullback x.π b) ≫ pullback.snd x.π b := by
    exact pullback.lift_snd _ _ _
  have hCfst : smulC ≫ pullback.fst (pullback.snd x.π b) a =
      (G ◁ pullback.fst (pullback.snd x.π b) a) ≫ smulB := by
    exact pullback.lift_fst _ _ _
  have hCfst_assoc {Z : Over S} (k : pullback x.π b ⟶ Z) :
      smulC ≫ pullback.fst (pullback.snd x.π b) a ≫ k =
        (G ◁ pullback.fst (pullback.snd x.π b) a) ≫ smulB ≫ k := by
    rw [← Category.assoc, hCfst, Category.assoc]
  have hCsnd : smulC ≫ pullback.snd (pullback.snd x.π b) a =
      snd G (pullback (pullback.snd x.π b) a) ≫ pullback.snd (pullback.snd x.π b) a := by
    exact pullback.lift_snd _ _ _
  constructor
  · refine { smul_hom := ?_ }
    change smulA ≫ iso.inv = (G ◁ iso.inv) ≫ smulC
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · dsimp only [iso]
        simp only [Category.assoc, hAfst, hBfst, hCfst, pullbackLeftPullbackSndIso_inv_fst,
          ← whiskerLeft_comp_assoc]
      · dsimp only [iso]
        simp only [Category.assoc, hAsnd_assoc, hBsnd, hCfst_assoc,
          pullbackLeftPullbackSndIso_inv_fst_snd, whiskerLeft_snd_assoc]
    · dsimp only [iso]
      simp only [Category.assoc, hAsnd, hCsnd, pullbackLeftPullbackSndIso_inv_snd_snd,
        whiskerLeft_snd_assoc]
  · refine { smul_hom := ?_ }
    change smulC ≫ iso.hom = (G ◁ iso.hom) ≫ smulA
    apply pullback.hom_ext
    · dsimp only [iso]
      simp only [Category.assoc, hAfst, hBfst, hCfst_assoc, pullbackLeftPullbackSndIso_hom_fst,
        ← whiskerLeft_comp_assoc]
    · dsimp only [iso]
      simp only [Category.assoc, hAsnd, hCsnd, pullbackLeftPullbackSndIso_hom_snd,
        whiskerLeft_snd_assoc]

end HodgeAtoms.Stack.QuotientStack
