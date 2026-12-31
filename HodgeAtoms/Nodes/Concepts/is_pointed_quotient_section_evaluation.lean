module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- A diagram evaluates the specified points when it has their unit
base labels, their actual values, and the canonical restrictions on
every change of quotient test. -/
@[blueprint "is_pointed_quotient_section_evaluation"]
def IsPointedQuotientSectionEvaluation {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type v} [Category.{w} D] (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    (B ⟶ E) → (Dᵒᵖ ⥤ A.action.Grothendieck) → Prop := by
  intro H R B E s e
  let labels := (yonedaGrp.obj G).singleObjSection.toFunctor
  exact e ⋙ Pseudofunctor.Grothendieck.forget A.action = B.op ⋙ labels ∧
    (∀ x, e.obj (op x) = (W.obj x).fiber.val.obj ⟨labels.obj (op (B.obj x)), ⟨⟨s.app x⟩⟩⟩) ∧
    ∀ {x y : D} (m : x ⟶ y), HEq (e.map m.op)
      (pointedQuotientEvaluationRestriction G A hF (W.map m) (B.map m) (s.app x) (s.app y)
        (s.naturality m)).val

end HodgeAtoms.Stack
