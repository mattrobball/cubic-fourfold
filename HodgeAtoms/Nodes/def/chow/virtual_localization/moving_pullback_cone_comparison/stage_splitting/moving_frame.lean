module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.fixed_moving
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.moving_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction.fixed
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.zero_marking
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof.api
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
/-- **The moving part on a mixed space.** Let `Y` be an equivariant closed substack of the fixed
stack. The moving part of the restricted obstruction complex, pulled back to `Y`, descends along
every frame to the two-term complex on the mixed space with terms the duals of the bundles
`N₁` and `N₀` which descend the terms of the moving resolution. -/
theorem GoodPairTorsorFrame.exists_moving_descent
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp D.fixed.stack D.fixed.action).X)
    (hN₀ : IsDescendedMovingCoefficient R 0 N₀) (hN₁ : IsDescendedMovingCoefficient R (-1) N₁)
    (Y : AffineEquivariantDMStack k 1) (b : Y.action.action ⟶ D.fixed.action.action)
    (hb : IsClosedImmersion und(b))
    {act : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hact : DmActionRealizesCoherentAction (X := Y.stack) act Y.action)
    {v d : ℤ} {a : EdidinGrahamStablePair (K := k) 1 v d} (𝔣 : GoodPairTorsorFrame Y act a)
    (hM : IsDeligneMumford (a.mixed (qMap Y)).X)
    {f : StackInGroupoids.Hom (a.mixed (qMap Y)).X (a.mixed (bMap Y)).X}
    (hB : IsAlgebraicStack (a.mixed (bMap Y)).X) (CM : RelativeDmCotangentPresentation f)
    (C : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    (δ : Desc(Y, act, (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj (Wₛ).movingCoproduct.cocone.pt))
    (hδ : RestrF(b; Y; act; (Wₛ).movingCoproduct.cocone.pt; R.moving.movingDescent, δ))
    {N' : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X)}
    {ν' : N' ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CM.cotangentObject hM hB)}
    {K' : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    {φ' : K' ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Y.isDM.1 hSₖ)}
    {δ' : Desc(Y, act, K')}
    (marked : 𝔣.Descends hM hB CM ν' C φ' δ')
    (i : ((dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj (Wₛ).movingCoproduct.cocone.pt) ⟶ K') (hi : IsEquivariantDerivedHom Y.isDM.1 act δ δ' i)
    (split : ∃ p : K' ⟶ ((dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj (Wₛ).movingCoproduct.cocone.pt), i ≫ p = 𝟙 _) :
    let P₀ : DifferentialStackModules (a.mixed (qMap Y)).X :=
      étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₀))]
    let P₁ : DifferentialStackModules (a.mixed (qMap Y)).X :=
      étale[stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₁))]
    ∃ (K : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X))
      (u : dmDegreeZero P₀ ⟶ K) (v : K ⟶ (dmDegreeZero P₁)⟦(1 : ℤ)⟧)
      (d : (dmDegreeZero P₁)⟦(1 : ℤ)⟧ ⟶ (dmDegreeZero P₀)⟦(1 : ℤ)⟧)
      (_ : Triangle.mk u v d ∈ distTriang _),
      𝔣.Descends hM hB CM (0 : K ⟶ _) C 0 δ := by
  intro P₀ P₁
  let dF := D.fixed.toStackOver.chowDimension
  let aF : EdidinGrahamStablePair (K := k) 1 (dF + 1) dF :=
    ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
  have hMF : IsDeligneMumford (a.mixed (qMap D.fixed)).X :=
    ((D.fixed.comparisons (dF + 1)).mixedDM aF).1
  refine (fixedMovingMarking R N₀ N₁ hN₀ hN₁ a hMF).elim fun hP h => ?_
  refine h.elim fun p h => h.elim fun O h => h.elim fun atlas h => ?_
  refine h.elim fun prod h => h.elim fun coord h => h.elim fun diff h => h.elim fun j hj => ?_
  refine (GoodPairTorsorFrame.exists_fixed_restriction (D := D) Y b hb (act := act)
    a hM hMF hP p O atlas prod coord R.moving.movingDescent j hj δ hδ).elim fun 𝔤 h => ?_
  refine h.elim fun j' hj' => ?_
  refine (GoodPairTorsorFrame.exists_moving_triangle (D := D) N₀ N₁ Y b a hM hMF diff).elim fun K h => ?_
  refine h.elim fun u h => h.elim fun v h => h.elim fun d h => h.elim fun hd e => ?_
  have hm := dmTorsorObjectMarking_precomp (X := Y.toStackOver) (G := Grp.X Tgrp) (action := act) (hX := Y.isDM.1) (dU := δ)
    (a.principalProjection (qMap Y)).left 𝔤.p 𝔤.isDM hM 𝔤.overlap j' hj' e.some
  exact ⟨K, u, v, d, hd, GoodPairTorsorFrame.descends_zero_of_marking
    (Y := Y) (F := D.inclusion.stack) D.inclusion.isDM b hb hact 𝔤 𝔣 hM hB CM C δ
    _ hm marked i hi split⟩

end HodgeAtoms
