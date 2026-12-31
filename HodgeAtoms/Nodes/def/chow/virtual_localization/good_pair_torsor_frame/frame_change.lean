module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.coordinate
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.retract
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.trunc_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.cech_rigidity
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left

import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.projection_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.change_marking
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.diagonal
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
/-- Let `Y` be a closed substack of a stack with trivial torus action. If an arrow on the mixed space
of `Y` is the descent of an equivariant arrow along one frame, it also descends along a frame marking an equivariant
object into which the source embeds as a summand. -/
theorem GoodPairTorsorFrame.descends_of_descends {Y : AffineEquivariantDMStack k r}
    {F : FppfSliceStack Sₖ}
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    (b : Y.action.action ⟶ (trivialEquivariantDMStack F hF r).action.action)
    (hb : IsClosedImmersion und(b))
    {act : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hact : DmActionRealizesCoherentAction (X := Y.stack) act Y.action)
    {v d : ℤ} {a : EdidinGrahamStablePair (K := k) r v d} (𝔣 𝔣' : GoodPairTorsorFrame Y act a)
    (hM : IsDeligneMumford (a.mixed (qMap Y)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap Y)).X (a.mixed (bMap Y)).X}
    (hB : IsAlgebraicStack (a.mixed (bMap Y)).X) (CM : RelativeDmCotangentPresentation f)
    {N : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X)}
    (ν : N ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB))
    (C : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ))
    (δ : Desc(Y, act, K)) (h : 𝔣.Descends hM hB CM ν C φ δ)
    {N' : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X)}
    {ν' : N' ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB)}
    {K' : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    {φ' : K' ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ)}
    {δ' : Desc(Y, act, K')}
    (marked : 𝔣'.Descends hM hB CM ν' C φ' δ')
    (i : K ⟶ K') (hi : IsEquivariantDerivedHom Y.isDM.1 act δ δ' i)
    (split : ∃ p : K' ⟶ K, i ≫ p = 𝟙 _) :
    𝔣'.Descends hM hB CM ν C φ δ := by
  obtain ⟨e⟩ := GoodPairTorsorFrame.frameMapIso hF b hb hact 𝔣' 𝔣
  obtain ⟨l, hl, cell, C', hMcot, hXcot, j, hj, eq⟩ :=
    (descends_iff 𝔣 hM hB CM ν C φ δ).mp h
  obtain ⟨_, _, _, _, _, _, j₁, hj₁, _⟩ :=
    (descends_iff 𝔣' hM hB CM ν' C φ' δ').mp marked
  let P := a.principalCover (qMap Y)
  let q := (a.principalProjection (qMap Y)).left
  let z := (StackOver.twoFibreProductSnd (qMap Y) a.classifying).left
  let U := a.pair.torsorObject
  let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1,0} z (schemeStackMap U.π.left)
  let t := schemeStackMap U.E.hom
  let hR := dmStackFibreProduct_isDeligneMumford q q 𝔣.isDM hM 𝔣.isDM
  let hGX := groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1
  let hT := groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1
  let hS := (schemeStack_isDeligneMumford Sₖ).isAlgebraicStack
  let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
  let j' := j ≪≫ ((dmEtaleDerivedTwoMorphism Y.isDM.1 𝔣.isDM e).app K).symm
  have hc := relativeDmCotangentDescent_val_congr_left 𝔣'.p t 𝔣'.overBase C C'
    Y.isDM.1 𝔣.isDM hS hU (α := e) (e' := 𝔣.overBase) (stackHomToScheme_ext _ _)
  refine (descends_iff 𝔣' hM hB CM ν C φ δ).mpr ⟨l, hl, cell, C', hMcot, ?_, j', ?_, ?_⟩
  · rw [← hc]
    infer_instance
  · obtain ⟨w, wa, wb, diag⟩ := dmKernelPair_diagonal q 𝔣.isDM hM hR
    refine torsorMarking_change_projection q 𝔣'.p act 𝔣'.overlap Y.isDM.1 𝔣.isDM hM hGX hT
      𝔣.p 𝔣.overlap e (𝔣.transition_coordinate 𝔣') hR j j₁ δ δ' hj hj₁ i hi split w wb ?_ (diag _ _)
    · intro x y
      exact torsor_cell_eq_of_diagonal (r := r) U.π z (Y := Y.toStackOver)
        Y.isDM.1 Y.isDM.2.1 _ _ x y w wa
  · refine eq.trans ?_
    rw [dmTruncatedPullback_change_projection 𝔣.p 𝔣'.p Y.isDM.1 𝔣.isDM e φ _ _ hc]
    exact (Category.assoc _ _ _).symm

end HodgeAtoms
