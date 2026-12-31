module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs

import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.frame_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.direct_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.qcoh
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.moving_qcoh
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_pullback_qcoh
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.moving_frame
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction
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
/-- Restriction of a descent along an equivariant map of stacks with torus action. -/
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

attribute [local irreducible] StackOver.ofSlice stackActionQuotientAtlasMap
  stackActionQuotientForget stackActionQuotient dmStackDerivedPullback

/-- A splitting on the underlying equivariant stack descends to a splitting of the
obstruction theories if their arrows are marked on torsor frames. -/
theorem isSplitObstructionRestriction_of_frames
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp D.fixed.stack D.fixed.action).X)
    (hN₀ : IsDescendedMovingCoefficient R 0 N₀) (hN₁ : IsDescendedMovingCoefficient R (-1) N₁)
    (Y : AffineEquivariantDMStack k 1) (b : Y.action.action ⟶ D.fixed.action.action)
    (hb : IsClosedImmersion und(b))
    {act : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hact : DmActionRealizesCoherentAction (X := Y.stack) act Y.action)
    {v d : ℤ} {a : EdidinGrahamStablePair (K := k) 1 v d} (𝔣 : GoodPairTorsorFrame Y act a)
    (hM : IsDeligneMumford (a.mixed (qMap Y)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap Y)).X (a.mixed (bMap Y)).X}
    (hB : IsAlgebraicStack (a.mixed (bMap Y)).X)
    {Z B : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z) (hBZ : IsAlgebraicStack B)
    (w : StackInGroupoids.Hom (a.mixed (qMap Y)).X Z)
    (p : StackInGroupoids.Hom Z B) (l : StackInGroupoids.Hom (a.mixed (bMap Y)).X B)
    (e : (w ≫ p : (a.mixed (qMap Y)).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ l)
    (E : RelativePerfectObstructionTheory p hZ hBZ)
    (E' : RelativePerfectObstructionTheory f hM hB)
    (C : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    {K₁ K : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    (φ₁ : K₁ ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ))
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ))
    (δ₁ : Desc(Y, act, K₁)) (δ' : Desc(Y, act, K))
    (δ : Desc(Y, act, (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj (Wₛ).movingCoproduct.cocone.pt))
    (hδ : RestrF(b; Y; act; (Wₛ).movingCoproduct.cocone.pt; R.moving.movingDescent, δ))
    (𝔤 : GoodPairTorsorFrame Y act a)
    (hY : 𝔤.Descends hM hB E'.presentation
      (E'.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) C φ₁ δ₁)
    (h : 𝔣.Descends hM hB E'.presentation
      (dmTruncatedPullback w hZ hM (E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent hZ hM hBZ hB p f w l e E.presentation E'.presentation).val)
      C φ δ')
    (i₁ : K₁ ⟶ K)
    (i₂ : (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj (Wₛ).movingCoproduct.cocone.pt ⟶ K)
    (hi : IsIso (biprod.desc i₁ i₂))
    (e₁ : IsEquivariantDerivedHom Y.isDM.1 act δ₁ δ' i₁)
    (e₂ : IsEquivariantDerivedHom Y.isDM.1 act δ δ' i₂)
    (hi₁ : i₁ ≫ φ = φ₁) (hi₂ : i₂ ≫ φ = 0) :
    let P₀ : DifferentialStackModules (a.mixed (qMap Y)).X :=
      étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₀))]
    let P₁ : DifferentialStackModules (a.mixed (qMap Y)).X :=
      étale[stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₁))]
    IsSplitObstructionRestriction hM hZ hBZ hB w p f l e E E' P₀ P₁ := by
  intro P₀ P₁
  letI := hi
  have split₁ : ∃ p, i₁ ≫ p = 𝟙 _ := by
    refine ⟨inv (biprod.desc i₁ i₂) ≫ biprod.fst, ?_⟩
    rw [← biprod.inl_desc_assoc i₁ i₂, IsIso.hom_inv_id_assoc, biprod.inl_fst]
  have split₂ : ∃ p, i₂ ≫ p = 𝟙 _ := by
    refine ⟨inv (biprod.desc i₁ i₂) ≫ biprod.snd, ?_⟩
    rw [← biprod.inr_desc_assoc i₁ i₂, IsIso.hom_inv_id_assoc, biprod.inr_snd]
  have h₁ := GoodPairTorsorFrame.descends_of_descends (F := D.inclusion.stack) (Y := Y)
    D.inclusion.isDM b hb hact 𝔤 𝔣 hM hB E'.presentation _ C φ₁ δ₁ hY h i₁ e₁ split₁
  refine (GoodPairTorsorFrame.exists_moving_descent R N₀ N₁ hN₀ hN₁ Y b hb hact 𝔣
    hM hB E'.presentation C δ hδ h i₂ e₂ split₂).elim fun L hL => ?_
  refine hL.elim fun u hu => hu.elim fun v hv => hv.elim fun d hd => hd.elim fun tri h₂ => ?_
  have hq := isDmSmallQcoh_moving hM
    (stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₀)))
    (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₁))) u v d tri
  refine (GoodPairTorsorFrame.exists_biprod_iso 𝔣 hM hB E'.presentation _ 0 _ C φ₁ 0 φ δ₁ δ δ'
    h₁ h₂ h i₁ i₂ hi e₁ e₂ hi₁ hi₂ (isDmSmallQcoh_resolution E') hq
    (dmStackDerivedPullback_isDmSmallQcoh w hZ hM _ (isDmSmallQcoh_resolution E))).elim fun σ hσ => ?_
  refine (isSplitObstructionRestriction_iff hM hZ hBZ hB w p f l e E E' P₀ P₁).mpr
    ⟨L, u, v, d, tri, σ, ?_⟩
  refine Eq.trans ?_ hσ
  exact congrArg (σ.hom ≫ ·) (dmTruncatedPullback_stage w hZ hM E.morphism
    (RelativeDmCotangentDescent hZ hM hBZ hB p f w l e E.presentation E'.presentation).val).symm

end HodgeAtoms
