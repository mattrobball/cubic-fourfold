module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

/-- An invertible modification `θ : act_A ≅ actSmul` between the coherent action morphism of `A`
and an action morphism `actSmul : T ×_S X ⟶ X` is the canonical strict-to-coherent comparison
for a strict slice action `actStrict` if, at every object `z = (t, y)` over a scheme `V`, its
component read in the total category of `X` is the image under `actStrict` at `t` of the unit
comparison `(X.val.mapId).hom` at `y`. -/
@[blueprint "is_strict_coherent_action_comparison"]
def IsStrictCoherentActionComparison {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (actStrict : StrictSliceGroupAction T X.val)
    (actSmul : StackInGroupoids.Hom
      (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor)
        (G := (OnBase X).X.toSchPseudofunctor))
      (coherentActionMorphism A).left actSmul) : Prop :=
  ∀ (V : Scheme.{u})
    (z : (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor.obj ⟨op V⟩),
    let inc := CoGrothendieck.ι (OnBase X).X.toSchPseudofunctor V
    let total := sliceExtensionTotalComparison X.val
    let y := total.obj (inc.obj
      (((groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).app ⟨op V⟩).toFunctor.obj z))
    let t := sliceExtensionActionGroupPoint X.property.1 X.property.2 V z
    let actFun := ((actStrict.fiberAction_V y.base ▸ (actStrict.fiberAction y.base).ρ t).asHom).toFunctor
    HEq (total.map (inc.map ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)))
      ((CoGrothendieck.ι X.val y.base).map
        (actFun.map ((X.val.mapId ⟨op y.base⟩).hom.toNatTrans.app y.fiber)))

end HodgeAtoms
