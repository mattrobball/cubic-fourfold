module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_action_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

/-- An equivariant morphism between coherent actions gives a square of their realized action maps. -/
theorem realizedActionMapSquare {S : Scheme.{u}} {G : Grp (Over S)} {Y X : FppfSliceStack S}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (α : B.action ⟶ A.action)
    {b : DmStackGroupAction (G := G.X) (OnBase Y).X (OnBase Y).toBase}
    {a : DmStackGroupAction (G := G.X) (OnBase X).X (OnBase X).toBase}
    (hb : DmActionRealizesCoherentAction b B) (ha : DmActionRealizesCoherentAction a A) :
    let i := coherentActionUnderlyingMap G Y B X A α
    Nonempty ((b.smul ≫ i.left : (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ (groupSchemeActionProductMap G.X i).left ≫ a.smul) := by
  intro i
  obtain ⟨e⟩ := hb.nonempty_actionMapCell
  obtain ⟨d⟩ := ha.nonempty_actionMapCell
  exact ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e.symm i.left ≪≫
    coherentActionMorphismCell B A α i (coherentActionUnderlyingMapComparison G Y B X A α)
      (coherentActionUnderlyingMapComparison_vertical G Y B X A α) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (groupSchemeActionProductMap G.X i).left d⟩

end HodgeAtoms
