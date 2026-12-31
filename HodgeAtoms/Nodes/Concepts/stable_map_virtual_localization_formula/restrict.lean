module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For a group scheme acting on a slice stack, an equivariant map from a trivial
action restricts along any morphism of stacks over the base. Its underlying map
is isomorphic to the corresponding composite. -/
theorem restrictTrivialEquivariantMap
    {S : Scheme.{0}} (T : Grp (Over S)) (F L X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (j : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2)
      (StackOver.ofSlice L.val L.property.1 L.property.2))
    (β : (trivialCoherentAction (yonedaGrp.obj T) L.val).action ⟶ A.action) :
    let B := trivialCoherentAction (yonedaGrp.obj T) F.val
    let D := trivialCoherentAction (yonedaGrp.obj T) L.val
    ∃ α : B.action ⟶ A.action, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice F.val F.property.1 F.property.2).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor))
      (coherentActionUnderlyingMap T F B X A α).left
      (j.left.vcomp (coherentActionUnderlyingMap T L D X A β).left)) := by
  intro B D
  let u := sliceMapOfStackOverHom (F := F) (H := L) j
  obtain ⟨t, -, ht⟩ := trivialCoherentAction_exists_lift (yonedaGrp.obj T) A u β
  refine ⟨t ≫ β, ?_⟩
  rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq, ht]
  let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
  let v : L.val ⟶ X.val := D.restrict ▸ A.restrict ▸ J.whiskerLeft β
  let e := StackOver.ofSliceMapComp F.property.1 L.property.1 X.property.1
    F.property.2 L.property.2 X.property.2 u v (u ≫ v)
    (Pseudofunctor.CoGrothendieck.mapCompIso u v).symm (fun _ => rfl)
  obtain ⟨eiso⟩ := ofSliceMap_sliceMapOfStackOverHom_iso (F := F) (H := L) j
  exact ⟨e.symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eiso
    (StackOver.ofSliceMap L.property.1 X.property.1 L.property.2 X.property.2 v).left⟩

end HodgeAtoms
