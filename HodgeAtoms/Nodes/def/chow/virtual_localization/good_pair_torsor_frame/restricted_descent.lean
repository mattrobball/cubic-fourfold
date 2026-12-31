module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame

import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.double_rigidity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.rigid_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.action_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_action_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.assoc_inverse

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "bMap" X:max => (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction
local notation "und(" f ")" => (coherentActionUnderlyingMap Tgrp _ _ _ _ f).left
local notation "Desc(" Y ", " act ", " K ")" =>
  EquivariantActionGroupoidDescent Sₖ (Grp.X Tgrp) (Y).isDM.1 act K
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
/-- `δ'` is the restriction of `δ` along the equivariant map `f` from `Y` to `Z`. -/
local notation "Restr(" f "; " Z ", " Y "; " actZ ", " actY "; " K "; " δ ", " δ' ")" =>
  IsRestrictedActionGroupoidIso und(f)
    (schemeStackMap (𝟙 Tgrp : Tgrp ⟶ Tgrp).hom.hom.left)
    (actFst (G := Grp.X Tgrp) (Z).toStackOver.toBase) (actFst (G := Grp.X Tgrp) (Y).toStackOver.toBase)
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Z).toStackOver) (actZ).smul
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Y).toStackOver) (actY).smul
    (Z).isDM.1 (Y).isDM.1
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Z).toStackOver (Z).isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1) K
    (EquivariantActionGroupoidDescent.descentIso δ) (EquivariantActionGroupoidDescent.descentIso δ')

/-- The descent of an object along the action groupoid of `Z` restricts along every equivariant map
`w : Y ⟶ Z`. -/
theorem exists_restrictedActionDescent {Y Z : AffineEquivariantDMStack k r}
    (w : Y.action.action ⟶ Z.action.action)
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    {actZ : DmStackGroupAction (G := Grp.X Tgrp) Z.toStackOver.X Z.toStackOver.toBase}
    (hactY : DmActionRealizesCoherentAction (X := Y.stack) actY Y.action)
    (hactZ : DmActionRealizesCoherentAction (X := Z.stack) actZ Z.action)
    {K : DerivedCategory (DifferentialStackModules Z.toStackOver.X)} (δ : Desc(Z, actZ, K)) :
    ∃ δ' : Desc(Y, actY, (dmStackDerivedPullback und(w) Z.isDM.1 Y.isDM.1).obj K),
      Restr(w; Z, Y; actZ, actY; K; δ, δ') := by
  let i := coherentActionUnderlyingMap Tgrp Y.stack Y.action Z.stack Z.action w
  obtain ⟨q, ⟨e⟩⟩ := exists_actionAssocInverse actY
  obtain ⟨s, h₀, h₁, h₂, rigid⟩ := exists_rigidDoubleUnit (r := r) (Y := Y.toStackOver)
    (Z := Z.toStackOver) actY Z.isDM.1 Z.isDM.2.1 q e
  obtain ⟨θ⟩ := realizedActionMapSquare (G := Tgrp) (Y := Y.stack) (X := Z.stack) w hactY hactZ
  refine exists_restrictedDescent_of_rigid (𝟙 (Grp.X Tgrp)) Y.isDM.1 Z.isDM.1 actY actZ
    (groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Tgrp Z.toStackOver Z.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tgrp Z.toStackOver Z.isDM.1)
    i.left (groupSchemeActionProductMap (Grp.X Tgrp) i).left (Over.w i) ?_
    (groupSchemeActionProductMap_left_snd _ i) θ s h₀ h₁ h₂
    (fun α β => actionProduct_cell_ext Tgrp (X := Z.stack) α β) rigid K δ
  refine (groupSchemeActionProductMap_left_fst _ i).trans ?_
  apply strongTrans_eq_of_pt (P := yoneda.obj (Grp.X Tgrp).left)
  intro V x
  exact (Category.comp_id _).symm

end HodgeAtoms
