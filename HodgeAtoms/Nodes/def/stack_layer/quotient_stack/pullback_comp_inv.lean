module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_equivariant
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Inverse of the composition comparison, as a fibre morphism. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_comp_inv"]
def pullbackCompInv {G P U W V : Over S} [GrpObj G] [ModObj G P]
    (a : V ⟶ W) (b : W ⟶ U) (x : QuotientStackObj G P U) :
    pullbackObj a (pullbackObj b x) ⟶ pullbackObj (a ≫ b) x where
  u := (pullbackLeftPullbackSndIso x.π b a).hom
  overT := by
    change (pullbackLeftPullbackSndIso x.π b a).hom ≫ pullback.snd x.π (a ≫ b) =
      pullback.snd (pullback.snd x.π b) a
    exact pullbackLeftPullbackSndIso_hom_snd x.π b a
  commutes := by
    change (pullbackLeftPullbackSndIso x.π b a).hom ≫
        (pullback.fst x.π (a ≫ b) ≫ x.eps) =
      pullback.fst (pullback.snd x.π b) a ≫ pullback.fst x.π b ≫ x.eps
    simp [pullbackLeftPullbackSndIso_hom_fst_assoc]
  isIso :=
    ⟨⟨(pullbackLeftPullbackSndIso x.π b a).inv,
        Iso.hom_inv_id (pullbackLeftPullbackSndIso x.π b a),
        Iso.inv_hom_id (pullbackLeftPullbackSndIso x.π b a)⟩⟩
  equivariant := (pullback_comp_iso_equivariant a b x).2

end HodgeAtoms.Stack.QuotientStack
