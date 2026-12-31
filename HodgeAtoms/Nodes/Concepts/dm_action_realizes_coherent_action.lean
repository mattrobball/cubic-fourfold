module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_unit_labelled_diagram
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The project's comparison notion (step of `Concepts.a33e322483824102c5c221fa`): the action
morphism of an action on the stack over the base is the one given by the labelled arrows of a
coherent action. The two-diagram condition below is this definition; no external source is
claimed for this specific encoding. -/
@[blueprint "dm_action_realizes_coherent_action"]
def DmActionRealizesCoherentAction {S : Scheme.{u}} {G : Grp (Over S)} {X : FppfSliceStack S}
    (act : DmStackGroupAction (G := G.X) (OnBase X).X (OnBase X).toBase)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) : Prop :=
  let P := (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor
  let proj : P ⟶ (OnBase X).X.toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
  let total := sliceExtensionTotalComparison X.val
  let point : P.CoGrothendieck ⥤ X.val.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map proj ⋙ total
  let moved : P.CoGrothendieck ⥤ X.val.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map act.smul ⋙ total
  let over := Pseudofunctor.CoGrothendieck.forget X.val
  let test := point ⋙ over
  let labels := (yonedaGrp.obj G).singleObjSection.toFunctor
  let forgetA := Pseudofunctor.Grothendieck.forget A.action
  ∃ (e₁ e₂ : P.CoGrothendieckᵒᵖ ⥤ A.action.Grothendieck)
    (h₁ : e₁ ⋙ forgetA = test.op ⋙ labels) (h₂ : e₂ ⋙ forgetA = test.op ⋙ labels)
    (i₁ : (coherentActionUnitLabelledDiagram A X.property.1 test e₁ h₁).val ≅ point)
    (i₂ : (coherentActionUnitLabelledDiagram A X.property.1 test e₂ h₂).val ≅ moved)
    (translate : e₁ ⟶ e₂),
    (∀ z, over.IsHomLift (𝟙 (test.obj z)) (i₁.hom.app z)) ∧
    (∀ z, over.IsHomLift (𝟙 (test.obj z)) (i₂.hom.app z)) ∧
    ∀ z : P.CoGrothendieck,
      let g := sliceExtensionActionGroupPoint X.property.1 X.property.2 z.base z.fiber
      let label : labels.obj (op (test.obj z)) ⟶ labels.obj (op (test.obj z)) :=
        ⟨𝟙 (op (test.obj z)), g⟩
      forgetA.map (translate.app (op z)) ≫ eqToHom (Functor.congr_obj h₂ (op z)) =
        eqToHom (Functor.congr_obj h₁ (op z)) ≫ label

end HodgeAtoms
