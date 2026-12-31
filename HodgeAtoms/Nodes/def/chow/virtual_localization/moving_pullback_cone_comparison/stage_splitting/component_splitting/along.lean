module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.fixed_equivariance
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.trunc_square_explicit
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.square_comparison
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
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
  @IsRestrictedActionGroupoidIso (Y).toStackOver.X (Z).toStackOver.X
    (groupSchemeActionProduct (Grp.X Tgrp) (Y).toStackOver).X
    (groupSchemeActionProduct (Grp.X Tgrp) (Z).toStackOver).X
    (schemeStack (Grp.X Tgrp).left) (schemeStack (Grp.X Tgrp).left) und(f)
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
  @IsRestrictedActionGroupoidIso (Y).toStackOver.X (Fₛ).X
    (groupSchemeActionProduct (Grp.X Tgrp) (Y).toStackOver).X
    (groupSchemeActionProduct (Grp.X Tₛ) Fₛ).X
    (schemeStack (Grp.X Tgrp).left) (schemeStack (Grp.X Tₛ).left) und(f)
    (schemeStackMap (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left)
    (actFst (G := Grp.X Tₛ) (Fₛ).toBase) (actFst (G := Grp.X Tgrp) (Y).toStackOver.toBase)
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tₛ) Fₛ) (aₛ).smul
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Y).toStackOver) (actY).smul
    hFₛ (Y).isDM.1 (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1) K
    (EquivariantActionGroupoidDescent.descentIso δ) (EquivariantActionGroupoidDescent.descentIso δ')

/-- The equivariant splitting on a closed substack compares the weight-zero arrow
and the arrow pulled back through the ambient component. -/
theorem exists_component_splitting_along
    (C : RelativeDmCotangentPresentation (Fₛ).toBase) (d : DescF((Wₛ).summand 1))
    (hd : IsEquivariantDerivedHom (X := (Fₛ).X) (toBase := (Fₛ).toBase)
      (G := Grp.X Tₛ) (K₁ := (Wₛ).summand 1) (K₂ := D.restrictedComplex)
      hFₛ aₛ d R.moving.descent ((Wₛ).split 1).i)
    {Y Z : AffineEquivariantDMStack k 1} (b : Y.action.action ⟶ D.fixed.action.action)
    (hb : IsClosedImmersion und(b)) (g : Z.action.action ⟶ D.ambient.action.action)
    (hg : IsClosedImmersion und(g)) (w : Y.action.action ⟶ Z.action.action)
    (cw : w ≫ g ≅ b ≫ D.equivariantInclusion)
    -- the theory on `Y`
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hactY : DmActionRealizesCoherentAction (X := Y.stack) actY Y.action)
    (CY : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    (cellY : (und(b) ≫ (D.fixed).toStackOver.toBase : (Y).toStackOver.X.toSchPseudofunctor ⟶
        (schemeStack Sₖ).toSchPseudofunctor) ≅
      (Y).toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor)
    -- the theory on `Z`
    {actZ : DmStackGroupAction (G := Grp.X Tgrp) Z.toStackOver.X Z.toStackOver.toBase}
    (hactZ : DmActionRealizesCoherentAction (X := Z.stack) actZ Z.action)
    (CZ : RelativeDmCotangentPresentation Z.toStackOver.toBase)
    (cellZ : (und(g) ≫ (D.ambient).toStackOver.toBase : (Z).toStackOver.X.toSchPseudofunctor ⟶
        (schemeStack Sₖ).toSchPseudofunctor) ≅
      (Z).toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor)
    (dZ : Desc(Z, actZ, (dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E))
    (hdZ : @IsRestrictedActionGroupoidIso Z.toStackOver.X D.ambient.toStackOver.X
      (groupSchemeActionProduct (Grp.X Tgrp) Z.toStackOver).X
      (groupSchemeActionProduct D.torus.val.X D.ambient.toStackOver).X
      (schemeStack (Grp.X Tgrp).left) (schemeStack D.torus.val.X.left) und(g) (schemeStackMap D.isogeny.hom.hom.left)
      (actFst (G := D.torus.val.X) D.ambient.toStackOver.toBase)
      (actFst (G := Grp.X Tgrp) Z.toStackOver.toBase)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.ambient.toStackOver) D.action.smul
      (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) Z.toStackOver) actZ.smul
      D.ambient.isDM.1 Z.isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.ambient.toStackOver D.ambient.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford Tgrp Z.toStackOver Z.isDM.1) D.theory.E
      D.theory.descent.descentIso dZ.descentIso)
    -- the restriction of the theory on `Z` to `Y`
    (cellW : (und(w) ≫ (Z).toStackOver.toBase : (Y).toStackOver.X.toSchPseudofunctor ⟶
        (schemeStack Sₖ).toSchPseudofunctor) ≅
      (Y).toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor)
    (dW : Desc(Y, actY, (dmStackDerivedPullback und(w) Z.isDM.1 Y.isDM.1).obj
      ((dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E)))
    (hdW : Restr(w; Z, Y; actZ, actY;
      (dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E; dZ, dW))
    (dY : Desc(Y, actY, (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj ((Wₛ).summand 1)))
    (hdY : RestrF(b; Y; actY; (Wₛ).summand 1; d, dY)) :
    let ψZ := dmTruncatedPullback (X := D.space.toStackOver.X) (Y := Z.toStackOver.X)
        und(g) D.space.isDM.1 Z.isDM.1 D.theory.phi ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent (X := D.space.toStackOver.X) (X' := Z.toStackOver.X)
              D.space.isDM.1 Z.isDM.1 hSₖ hSₖ D.space.toStackOver.toBase
            (Z).toStackOver.toBase und(g) (𝟙 (schemeStack Sₖ).toSchPseudofunctor) cellZ D.theory.presentation CZ).val
    let ψW := dmTruncatedPullback (X := Z.toStackOver.X) (Y := Y.toStackOver.X)
        und(w) Z.isDM.1 Y.isDM.1 ψZ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent (X := Z.toStackOver.X) (X' := Y.toStackOver.X)
              Z.isDM.1 Y.isDM.1 hSₖ hSₖ (Z).toStackOver.toBase
            (Y).toStackOver.toBase und(w) (𝟙 (schemeStack Sₖ).toSchPseudofunctor) cellW CZ CY).val
    let ψY := dmTruncatedPullback (X := (Fₛ).X) (Y := Y.toStackOver.X)
        und(b) hFₛ Y.isDM.1 (fixedObstructionArrow R C) ≫
      (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent (X := (Fₛ).X) (X' := Y.toStackOver.X)
          hFₛ Y.isDM.1 hSₖ hSₖ (Fₛ).toBase Y.toStackOver.toBase und(b)
          (𝟙 (schemeStack Sₖ).toSchPseudofunctor) cellY C CY).val
    let P := dmStackDerivedPullback und(b) hFₛ Y.isDM.1
    let E := (dmStackDerivedPullback und(w) Z.isDM.1 Y.isDM.1).obj
      ((dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E)
    ∃ (dM : Desc(Y, actY, P.obj (Wₛ).movingCoproduct.cocone.pt))
      (_ : RestrF(b; Y; actY; (Wₛ).movingCoproduct.cocone.pt; R.moving.movingDescent, dM))
      (i₁ : P.obj ((Wₛ).summand 1) ⟶ E) (i₂ : P.obj (Wₛ).movingCoproduct.cocone.pt ⟶ E),
      IsEquivariantDerivedHom Y.isDM.1 actY dY dW i₁ ∧
      IsEquivariantDerivedHom Y.isDM.1 actY dM dW i₂ ∧
      IsIso (biprod.desc i₁ i₂) ∧ i₁ ≫ ψW = ψY ∧ i₂ ≫ ψW = 0 := by
  intro ψZ ψW ψY
  have sq := exists_restriction_comparison R C b hb g hg w cw
    hactY CY cellY hactZ CZ cellZ dZ hdZ cellW dW hdW
  have sp := exists_component_splitting (D := D) R C d hd (Y := Y) b (actY := actY) hactY CY
  have useSq := @sp cellY dY hdY _ dW ψW
  dsimp +instances only [HasEquivariantComponentSplitting, TorusObstructionFixedData.fixed, trivialEquivariantDMStack,
    StackOver.toOver, EquivariantDMStack.toStackOver, ψW, ψZ, ψY] at useSq sq ⊢
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have res := useSq sq
  exact res

end HodgeAtoms
