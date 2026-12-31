module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.along
import HodgeAtoms.Nodes.Concepts.good_pair_original_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.group_transition
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (D.fixed.toStackOver)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "bMap" X:max => (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction
local notation "und(" f ")" => (coherentActionUnderlyingMap Tgrp _ _ _ _ f).left
local notation "étale[" N "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj (stackFiniteLocallyFree_toEtale N)
local notation "Desc(" Y ", " act ", " K ")" =>
  EquivariantActionGroupoidDescent Sₖ (Grp.X Tgrp) (Y).isDM.1 act K
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
local notation "DescF(" K ")" =>
  EquivariantActionGroupoidDescent Sₖ (Grp.X Tₛ) hFₛ aₛ K
    (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)
/-- Restriction of a descent on the fixed stack along an equivariant map to it. -/
local notation "RestrF(" f "; " Y "; " actY "; " K "; " δ ", " δ' ")" =>
  IsRestrictedActionGroupoidIso und(f)
    (schemeStackMap (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left)
    (actFst (G := Grp.X Tₛ) (Fₛ).toBase) (actFst (G := Grp.X Tgrp) (Y).toStackOver.toBase)
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tₛ) Fₛ) (aₛ).smul
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Y).toStackOver) (actY).smul
    hFₛ (Y).isDM.1 (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1) K
    (EquivariantActionGroupoidDescent.descentIso δ) (EquivariantActionGroupoidDescent.descentIso δ')

local notation "cov(" a ", " Y ")" => ((a).principalProjection (qMap Y)).left
local notation "uMap(" a ", " q ")" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q (a).classifying).left
    (schemeStackMap (a).pair.torsorObject.π.left) :
      StackInGroupoids.Hom ((a).principalCover q).X (schemeStack (a).pair.torsorObject.E.left))

/-- A marking over the fixed mixed space restricts to a marking over an equivariant
closed substack, in the frame obtained by restricting the principal cover. -/
theorem GoodPairTorsorFrame.exists_fixed_restriction
    (Y : AffineEquivariantDMStack k 1) (b : Y.action.action ⟶ D.fixed.action.action)
    (hb : IsClosedImmersion und(b))
    {act : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) 1 v d)
    (hM : IsDeligneMumford (a.mixed (qMap Y)).X)
    (hMF : IsDeligneMumford (a.mixed (qMap D.fixed)).X)
    (hP : IsDeligneMumford (a.principalCover (qMap D.fixed)).X)
    (p : StackInGroupoids.Hom (a.principalCover (qMap D.fixed)).X (Fₛ).X)
    (O : DmTorsorActionOverlap (X := Fₛ) (G := (Tₛ).X) cov(a, D.fixed) p aₛ)
    (atlas : IsTwoCartesian cov(a, D.fixed) p (a.toQuotient (qMap D.fixed)).left
      (stackActionQuotientAtlasMap Tgrp D.fixed.stack D.fixed.action).left)
    (prod : IsTwoCartesian p uMap(a, qMap D.fixed) (Fₛ).toBase (schemeStackMap a.pair.torsorObject.E.hom))
    (coord : O.transition.vcomp (actFst (G := (Tₛ).X) (Fₛ).toBase) =
      (a.cechGroupTransition (qMap D.fixed)).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left))
    {E : DerivedCategory (DifferentialStackModules (a.mixed (qMap D.fixed)).X)}
    {K : DerivedCategory (DifferentialStackModules (Fₛ).X)}
    (β : DescF(K))
    (j : (dmStackDerivedPullback cov(a, D.fixed) hMF hP).obj E ≅
      (dmStackDerivedPullback p hFₛ hP).obj K)
    (hj : DmEquivariantTorsorObjectMarking cov(a, D.fixed) p aₛ O hFₛ hP hMF
      (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
      (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) j β)
    (δ : Desc(Y, act, (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj K))
    (hδ : RestrF(b; Y; act; K; β, δ)) :
    ∃ (𝔤 : GoodPairTorsorFrame Y act a)
      (j' : (dmStackDerivedPullback cov(a, Y) hM 𝔤.isDM).obj
        ((dmStackDerivedPullback (a.mixedMap Y D.fixed b).left hMF hM).obj E) ≅
        (dmStackDerivedPullback 𝔤.p Y.isDM.1 𝔤.isDM).obj
          ((dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj K)),
      DmEquivariantTorsorObjectMarking cov(a, Y) 𝔤.p act 𝔤.overlap Y.isDM.1 𝔤.isDM hM
        (groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
        (groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1) j' δ := by
  obtain ⟨κ, p', ⟨cq⟩, hu, ⟨cp⟩, -, cart₁, cart₂⟩ :=
    exists_principalCover_restriction Y D.fixed b a p atlas prod
  obtain ⟨ez, sq, h₁, h₂, h₃, h₄⟩ := exists_cell_of_isTwoCartesian cart₂
  obtain ⟨hP', -⟩ := goodPairOriginalCotangentBaseChange a (qMap Y) Y.toStackOver Y.isDM.1 p'
    ez sq h₁ h₂ h₃ h₄
  obtain ⟨n, hn, before, after, hd⟩ :=
    (isRestrictedActionGroupoidIso_iff _ _ _ _ _ _ _ _ _ _ _ _ K β.descentIso δ.descentIso).mp hδ
  let m := (a.mixedMap Y D.fixed b).left
  obtain ⟨κ₂, k₁, k₂, over⟩ := exists_overlap_restrictedMarking_along
    (Z := Y.toStackOver) (X := Fₛ) (G := (Tₛ).X) (G₁ := Grp.X Tgrp) (i := und(b))
    (az := act) (act := aₛ) n before after
    (fun x => (isClosedImmersion_fibrewise_fullyFaithful _ hb x.as.unop).2)
    (fun x => (isClosedImmersion_fibrewise_fullyFaithful _ hb x.as.unop).1)
    cov(a, D.fixed) p cov(a, Y) p' O hFₛ Y.isDM.1 hP hMF hP' hM
    (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    j β hj κ m cq cp (Iso.refl ((dmStackDerivedPullback m hMF hM).obj E))
  let T := a.cechActionTransition (qMap Y) Y.toStackOver p' ez
  have hG : T.val.vcomp (n.vcomp (actFst (G := (Tₛ).X) (Fₛ).toBase)) =
      κ₂.vcomp (O.transition.vcomp (actFst (G := (Tₛ).X) (Fₛ).toBase)) := by
    rw [hn, coord, ← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc κ₂]
    exact congrArg (fun x => Pseudofunctor.StrongTrans.vcomp x (schemeStackMap
      (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left))
      (T.property.1.trans (cechGroupTransition_restriction a (qMap D.fixed) (qMap Y) κ hu κ₂ k₁ k₂))
  obtain ⟨O', hT, mark⟩ := over T.val T.property.2 hG
  let 𝔤 : GoodPairTorsorFrame Y act a := ⟨p', ez, hP', O', cart₁, cart₂, hT⟩
  exact ⟨𝔤, _, mark δ hd⟩
end HodgeAtoms
