module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

import HodgeAtoms.Nodes.Concepts.good_pair_original_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.group_transition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.overlap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.mixed_cotangent
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.stage_square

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

/-- Let `w : Y ⟶ Z` be an equivariant closed immersion. If an arrow on the mixed space of `Z` is the
descent of an equivariant arrow on `Z` along a frame, then its restriction to the mixed space of `Y`
is the descent of the restricted arrow along some frame. -/
theorem GoodPairTorsorFrame.exists_descends_restriction {Y Z : AffineEquivariantDMStack k r}
    (w : Y.action.action ⟶ Z.action.action) (hw : IsClosedImmersion und(w))
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    {actZ : DmStackGroupAction (G := Grp.X Tgrp) Z.toStackOver.X Z.toStackOver.toBase}
    (hactY : DmActionRealizesCoherentAction (X := Y.stack) actY Y.action)
    (hactZ : DmActionRealizesCoherentAction (X := Z.stack) actZ Z.action)
    {jZ dZ jY dY : ℤ} (a : EdidinGrahamStablePair (K := k) r jZ dZ) (hb : dY - jY < (a.codim : ℤ)) :
    let b : EdidinGrahamStablePair (K := k) r jY dY :=
      ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
    let m : StackInGroupoids.Hom (b.mixed (qMap Y)).X (a.mixed (qMap Z)).X :=
      (stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action a.classifying Z.stack Z.action w).left
    ∀ (hMZ : IsDeligneMumford (a.mixed (qMap Z)).X) (hMY : IsDeligneMumford (b.mixed (qMap Y)).X)
      {fZ : StackInGroupoids.Hom (a.mixed (qMap Z)).X (a.mixed (bMap Z)).X}
      {fY : StackInGroupoids.Hom (b.mixed (qMap Y)).X (b.mixed (bMap Y)).X}
      (hBZ : IsAlgebraicStack (a.mixed (bMap Z)).X) (hBY : IsAlgebraicStack (b.mixed (bMap Y)).X)
      (CMZ : RelativeDmCotangentPresentation fZ) (CMY : RelativeDmCotangentPresentation fY)
      -- the comparison of the two mixed spaces of the point
      (l : StackInGroupoids.Hom (b.mixed (bMap Y)).X (a.mixed (bMap Z)).X) (_ : l.IsFiberwiseEquiv)
      (_ : Nonempty ((l ≫ (StackOver.twoFibreProductSnd (bMap Z) a.classifying).left :
          (b.mixed (bMap Y)).X.toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
        (StackOver.twoFibreProductSnd (bMap Y) a.classifying).left))
      (e : (m ≫ fZ : (b.mixed (qMap Y)).X.toSchPseudofunctor ⟶
          (a.mixed (bMap Z)).X.toSchPseudofunctor) ≅ fY ≫ l)
      -- the arrow on the mixed space of `Z` and the equivariant arrow on `Z`
      {N : DerivedCategory (DifferentialStackModules (a.mixed (qMap Z)).X)}
      (ν : N ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CMZ.cotangentObject hMZ hBZ))
      (CZ : RelativeDmCotangentPresentation Z.toStackOver.toBase)
      (CY : RelativeDmCotangentPresentation Y.toStackOver.toBase)
      (cell : (und(w) ≫ Z.toStackOver.toBase : Y.toStackOver.X.toSchPseudofunctor ⟶
          (schemeStack Sₖ).toSchPseudofunctor) ≅
        Y.toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor)
      {K : DerivedCategory (DifferentialStackModules Z.toStackOver.X)}
      (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CZ.cotangentObject Z.isDM.1 hSₖ))
      (δ : Desc(Z, actZ, K))
      (δ' : Desc(Y, actY, (dmStackDerivedPullback und(w) Z.isDM.1 Y.isDM.1).obj K))
      (_ : Restr(w; Z, Y; actZ, actY; K; δ, δ'))
      (𝔣 : GoodPairTorsorFrame Z actZ a) (_ : 𝔣.Descends hMZ hBZ CMZ ν CZ φ δ),
      ∃ 𝔣' : GoodPairTorsorFrame Y actY b,
        𝔣'.Descends hMY hBY CMY
          (dmTruncatedPullback m hMZ hMY ν ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
            (RelativeDmCotangentDescent hMZ hMY hBZ hBY fZ fY m l e CMZ CMY).val)
          CY
          (dmTruncatedPullback und(w) Z.isDM.1 Y.isDM.1 φ ≫
            (DerivedCategory.TStructure.t.truncGE (-1)).map
              (RelativeDmCotangentDescent Z.isDM.1 Y.isDM.1 hSₖ hSₖ Z.toStackOver.toBase
                Y.toStackOver.toBase und(w) (𝟙 (schemeStack Sₖ).toSchPseudofunctor) cell CZ CY).val)
          δ' := by
  intro b m hMZ hMY fZ fY hBZ hBY CMZ CMY l hl hsl e N ν CZ CY cell K φ δ δ' hδ 𝔣 h𝔣
  obtain ⟨sl⟩ := hsl
  obtain ⟨b₀, ⟨hb₀⟩, c, C, -, -, j, mark, harr⟩ :=
    (GoodPairTorsorFrame.descends_iff 𝔣 hMZ hBZ CMZ ν CZ φ δ).mp h𝔣
  obtain ⟨κ, p', ⟨cq⟩, hu, ⟨cp⟩, -, cart₁, cart₂⟩ :=
    exists_principalCover_restriction Y Z w b 𝔣.p 𝔣.cartesian_atlas 𝔣.cartesian_torsor
  rw [b.mixedMap_eq] at cq
  obtain ⟨ez, sq, h₁, h₂, h₃, h₄⟩ := exists_cell_of_isTwoCartesian cart₂
  obtain ⟨hP', hx⟩ := goodPairOriginalCotangentBaseChange b (qMap Y) Y.toStackOver Y.isDM.1 p'
    ez sq h₁ h₂ h₃ h₄
  let U := a.pair.torsorObject
  let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
  let u' : StackInGroupoids.Hom (b.principalCover (qMap Y)).X (schemeStack U.E.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd (qMap Y) a.classifying).left
      (schemeStackMap U.π.left)
  let C' : RelativeDmCotangentPresentation u' :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hP' hU hU.nonempty_smoothAtlas.some
  obtain ⟨n, hn, β, βact, hd⟩ :=
    (isRestrictedActionGroupoidIso_iff _ _ _ _ _ _ _ _ _ _ _ _ K δ.descentIso δ'.descentIso).mp hδ
  have hn' : n.vcomp (actFst (G := Grp.X Tgrp) Z.toStackOver.toBase) =
      actFst (G := Grp.X Tgrp) Y.toStackOver.toBase := by
    refine hn.trans ?_
    apply strongTrans_eq_of_pt (P := yoneda.obj (Grp.X Tgrp).left)
    intro V x
    exact Category.comp_id (((actFst (G := Grp.X Tgrp) Y.toStackOver.toBase).app
      ⟨Opposite.op V⟩).toFunctor.obj x).down.as
  obtain ⟨κ₂, k₁, k₂, over⟩ := exists_overlap_restrictedMarking_of_cells
    (Z := Y.toStackOver) (X := Z.toStackOver) (G := Grp.X Tgrp) (i := und(w))
    (az := actY) (act := actZ) n hn' β βact
    (fun x => (isClosedImmersion_fibrewise_fullyFaithful _ hw x.as.unop).2)
    (fun x => (isClosedImmersion_fibrewise_fullyFaithful _ hw x.as.unop).1)
    (a.principalProjection (qMap Z)).left 𝔣.p (b.principalProjection (qMap Y)).left p' 𝔣.overlap
    (by rw [𝔣.transition_eq]; exact (a.cechActionTransition (qMap Z) Z.toStackOver 𝔣.p 𝔣.overBase).property.2)
    Z.isDM.1 Y.isDM.1 𝔣.isDM hMZ hP' hMY
    (groupSchemeActionProduct_isDeligneMumford Tgrp Z.toStackOver Z.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tgrp Z.toStackOver Z.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    j δ mark κ m cq cp (Iso.refl ((dmStackDerivedPullback m hMZ hMY).obj N))
  have hG : (b.cechActionTransition (qMap Y) Y.toStackOver p' ez).val.vcomp
        (actFst (G := Grp.X Tgrp) Y.toStackOver.toBase) =
      κ₂.vcomp (𝔣.overlap.transition.vcomp (actFst (G := Grp.X Tgrp) Z.toStackOver.toBase)) := by
    rw [𝔣.transition_eq]
    exact (b.cechActionTransition (qMap Y) Y.toStackOver p' ez).property.1.trans
      ((cechGroupTransition_restriction b (qMap Z) (qMap Y) κ hu κ₂ k₁ k₂).trans
        (congrArg κ₂.vcomp (a.cechActionTransition (qMap Z) Z.toStackOver 𝔣.p 𝔣.overBase).property.1.symm))
  obtain ⟨O', hT, mark'⟩ := over (b.cechActionTransition (qMap Y) Y.toStackOver p' ez).val
    (b.cechActionTransition (qMap Y) Y.toStackOver p' ez).property.2 hG
  obtain ⟨b', ⟨ε⟩, c', harr'⟩ := exists_restrictedTruncatedTorsorArrow
    (e := e) 𝔣.isDM hP' hU _ _ b₀ c _ κ u' hu cq hl _
    (absoluteMixedStageSnd_isFiberwiseEquiv (qMap Z) a) CMZ CMY ν C C' Z.isDM.1 Y.isDM.1 hSₖ
    CZ CY und(w) cell 𝔣.p _ 𝔣.overBase p' cp ez φ j harr
  let 𝔣' : GoodPairTorsorFrame Y actY b := ⟨p', ez, hP', O', cart₁, cart₂, hT⟩
  have hβ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b' sl.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) b' l _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε _ ≪≫ hb₀
  refine ⟨𝔣', (GoodPairTorsorFrame.descends_iff 𝔣' hMY hBY CMY _ CY _ δ').mpr ?_⟩
  exact ⟨b', ⟨hβ⟩, c', C', goodPairMixedCotangent_isIso (X := Y) (a := b) hP' hMY hBY
    CMY b' ⟨hβ⟩ c' C', hx CY C', _, mark' δ' hd, harr'⟩

end HodgeAtoms
