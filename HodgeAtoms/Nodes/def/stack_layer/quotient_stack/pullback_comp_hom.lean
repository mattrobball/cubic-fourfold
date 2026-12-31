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

/-- The composition comparison as a morphism of `[P/G]` over `V`: the canonical isomorphism
`E ×_U V → (E ×_U W) ×_W V`. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_comp_hom"]
def pullbackCompHom {G P U W V : Over S} [GrpObj G] [ModObj G P]
    (a : V ⟶ W) (b : W ⟶ U) (x : QuotientStackObj G P U) :
    pullbackObj (a ≫ b) x ⟶ pullbackObj a (pullbackObj b x) where
  u := (pullbackLeftPullbackSndIso x.π b a).inv
  overT := by
    change (pullbackLeftPullbackSndIso x.π b a).inv ≫
        pullback.snd (pullback.snd x.π b) a =
      pullback.snd x.π (a ≫ b)
    exact pullbackLeftPullbackSndIso_inv_snd_snd x.π b a
  commutes := by
    change (pullbackLeftPullbackSndIso x.π b a).inv ≫
        (pullback.fst (pullback.snd x.π b) a ≫ pullback.fst x.π b ≫ x.eps) =
      pullback.fst x.π (a ≫ b) ≫ x.eps
    simp [pullbackLeftPullbackSndIso_inv_fst_assoc]
  isIso :=
    ⟨⟨(pullbackLeftPullbackSndIso x.π b a).hom,
        Iso.inv_hom_id (pullbackLeftPullbackSndIso x.π b a),
        Iso.hom_inv_id (pullbackLeftPullbackSndIso x.π b a)⟩⟩
  equivariant := (pullback_comp_iso_equivariant a b x).1

end HodgeAtoms.Stack.QuotientStack
