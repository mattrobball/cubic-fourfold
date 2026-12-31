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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.cech_rigidity
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.projection_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.change_marking
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.diagonal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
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
/-- Transport an object marking across a frame change using its embedding
as an equivariant summand of a marked object. The zero arrows then descend. -/
theorem GoodPairTorsorFrame.descends_zero_of_marking {Y : AffineEquivariantDMStack k r}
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
    (C : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    (δ : Desc(Y, act, K))
    (j : (dmStackDerivedPullback (a.principalProjection (qMap Y)).left hM 𝔣.isDM).obj N ≅
      (dmStackDerivedPullback 𝔣.p Y.isDM.1 𝔣.isDM).obj K)
    (hj : DmEquivariantTorsorObjectMarking (a.principalProjection (qMap Y)).left 𝔣.p act 𝔣.overlap
      Y.isDM.1 𝔣.isDM hM (groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
      (groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1) j δ)
    {N' : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X)}
    {ν' : N' ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB)}
    {K' : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    {φ' : K' ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ)}
    {δ' : Desc(Y, act, K')}
    (marked : 𝔣'.Descends hM hB CM ν' C φ' δ')
    (i : K ⟶ K') (hi : IsEquivariantDerivedHom Y.isDM.1 act δ δ' i)
    (split : ∃ p : K' ⟶ K, i ≫ p = 𝟙 _) :
    𝔣'.Descends hM hB CM (0 : N ⟶ _) C (0 : K ⟶ _) δ := by
  obtain ⟨e⟩ := GoodPairTorsorFrame.frameMapIso hF b hb hact 𝔣' 𝔣
  obtain ⟨l, hl, cell, C', hMcot, hXcot, j₁, hj₁, _⟩ :=
    (descends_iff 𝔣' hM hB CM ν' C φ' δ').mp marked
  let q := (a.principalProjection (qMap Y)).left
  let z := (StackOver.twoFibreProductSnd (qMap Y) a.classifying).left
  let U := a.pair.torsorObject
  let hGX := groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1
  let hT := groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1
  let hR := dmStackFibreProduct_isDeligneMumford q q 𝔣.isDM hM 𝔣.isDM
  let j' := j ≪≫ ((dmEtaleDerivedTwoMorphism Y.isDM.1 𝔣.isDM e).app K).symm
  refine (descends_iff 𝔣' hM hB CM (0 : N ⟶ _) C (0 : K ⟶ _) δ).mpr
    ⟨l, hl, cell, C', hMcot, hXcot, j', ?_, ?_⟩
  · obtain ⟨w, wa, wb, diag⟩ := dmKernelPair_diagonal q 𝔣.isDM hM hR
    refine torsorMarking_change_projection q 𝔣'.p act 𝔣'.overlap Y.isDM.1 𝔣.isDM hM hGX hT
      𝔣.p 𝔣.overlap e (𝔣.transition_coordinate 𝔣') hR j j₁ δ δ' hj hj₁ i hi split w wb ?_ (diag _ _)
    · intro x y
      exact torsor_cell_eq_of_diagonal (r := r) U.π z (Y := Y.toStackOver)
        Y.isDM.1 Y.isDM.2.1 _ _ x y w wa
  · rw [dmTruncatedPullback_zero, dmTruncatedPullback_zero, Limits.zero_comp,
      Limits.zero_comp, Limits.comp_zero]

end HodgeAtoms
