module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_section_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.Concepts.grothendieck_lift_over_composite
import all HodgeAtoms.Nodes.Concepts.groupoid_grothendieck_fibre_reversal

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- At a section the unit-labelled diagram recovers the actual value of the
equivariant family, including its test object. -/
theorem pointedEvaluation_unit_object {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type v} [Category.{w} D] (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (s : B ⟶ E) (x : D),
      let e := pointedQuotientEvaluationFunctor G A hF W s
      let d := coherentActionUnitLabelledDiagram A hF B e.val e.property.1
      let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj (W.obj x).base)
        (B.obj x) (s.app x) (W.obj x).fiber
      d.val.obj x = ⟨B.obj x, y⟩ := by
  obtain ⟨a, rfl⟩ := A
  intros
  rfl

end HodgeAtoms.Stack
