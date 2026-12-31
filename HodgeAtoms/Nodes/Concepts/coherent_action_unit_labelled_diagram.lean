module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.groupoid_grothendieck_fibre_reversal
public import HodgeAtoms.Nodes.Concepts.grothendieck_lift_over_composite
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃ r

set_option backward.isDefEq.respectTransparency false

/-- A diagram of evaluations whose labels are the unit labels on tests
gives a diagram in the underlying fibred category over exactly those tests. -/
@[blueprint "coherent_action_unit_labelled_diagram"]
def coherentActionUnitLabelledDiagram {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₃,u₃}}
    (A : CoherentGroupPresheafAction G F) (hF : ∀ x : Cᵒᵖ, IsGroupoid (F.obj ⟨x⟩))
    (b : D ⥤ C) (e : Dᵒᵖ ⥤ A.action.Grothendieck)
    (h : e ⋙ Pseudofunctor.Grothendieck.forget A.action = b.op ⋙ G.singleObjSection.toFunctor) :
    { V : D ⥤ F.CoGrothendieck // V ⋙ Pseudofunctor.CoGrothendieck.forget F = b } := by
  obtain ⟨a,rfl⟩ := A
  let j := G.singleObjSection.toFunctor
  let X := j.toPseudofunctor.comp a
  let v := grothendieckLiftOverComposite a j b.op e h
  let d := v.val.rightOp ⋙ groupoidGrothendieckFibreReversal X hF
  refine ⟨d, ?_⟩
  change (v.val ⋙ Pseudofunctor.Grothendieck.forget X).unop = b
  exact congrArg (fun k : Dᵒᵖ ⥤ Cᵒᵖ => k.unop) v.property

end HodgeAtoms
