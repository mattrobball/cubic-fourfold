module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.split_rigidity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.coordinate_isogeny.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.group_coordinate
 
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

/-- The pullback comparison in a square over the fixed inclusion is equivariant for
the restricted descent on each side. -/
theorem restrictionComparison_fixed_equivariant
    {Y Z : AffineEquivariantDMStack k 1} (b : Y.action.action ⟶ D.fixed.action.action)
    (g : Z.action.action ⟶ D.ambient.action.action) (w : Y.action.action ⟶ Z.action.action)
    (m : StackInGroupoids.Hom Y.toStackOver.X D.space.toStackOver.X)
    (c : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (und(b).vcomp D.underlyingInclusion.left) m)
    (d : @Iso _ Pseudofunctor.StrongTrans.homCategory (und(w).vcomp und(g)) m)
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    {actZ : DmStackGroupAction (G := Grp.X Tgrp) Z.toStackOver.X Z.toStackOver.toBase}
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
    (dW : Desc(Y, actY, (dmStackDerivedPullback und(w) Z.isDM.1 Y.isDM.1).obj
      ((dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E)))
    (hdW : Restr(w; Z, Y; actZ, actY;
      (dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E; dZ, dW)) :
    let left := restrictionComparison und(b) D.underlyingInclusion.left m c D.space.isDM.1 hFₛ Y.isDM.1 D.theory.E ≪≫
      (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).mapIso (eqToIso D.restrictedComplex_spec).symm
    let right := restrictionComparison und(w) und(g) m d D.space.isDM.1 Z.isDM.1 Y.isDM.1 D.theory.E
    ∀ δ : Desc(Y, actY, (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj D.restrictedComplex),
        RestrF(b; Y; actY; D.restrictedComplex; R.moving.descent, δ) →
        IsEquivariantDerivedHom Y.isDM.1 actY δ dW (left.symm ≪≫ right).hom := by
  intro left right δ hδ
  let j := und(b)
  let i := D.underlyingInclusion.left
  let hXG := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1
  let hYG := groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1
  let hYT := groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1
  let hZG := groupSchemeActionProduct_isDeligneMumford Tgrp Z.toStackOver Z.isDM.1
  let hFG := groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ
  let π := schemeStackMap D.isogeny.hom.hom.left
  let ρ := (splitTorusOverSpecIso k (ULift (Fin 1))).inv
  refine isEquivariantDerivedHom_of_restriction_square
    (G := Grp.X Tgrp) (H := D.torus.val.X) (T := Grp.X Tₛ)
    (X := D.space.toStackOver) (L := Fₛ) (F := Y.toStackOver) (Z := Z.toStackOver)
    D.space.isDM.1 hFₛ Y.isDM.1 Z.isDM.1 D.action aₛ actY actZ
    hXG hFG hYG hZG hYT j i und(w) und(g) m c d π
    (schemeStackMap ρ.hom.hom.left) D.coordinateIsogeny
    (schemeStackMap (𝟙 Tgrp : Tgrp ⟶ Tgrp).hom.hom.left) ?_ ?_ ?_
    D.theory.E D.restrictedComplex D.restrictedComplex_spec D.theory.descent.descentIso
    R.moving.descent.descentIso (R.moving.restrictedDescentIso D) dZ.descentIso
    δ dW ?_ ?_ ?_ ?_ ?_
  · rw [D.coordinateIsogeny_eq]
    exact schemeStackMap_comp_grp_eq ρ ((splitTorusOverSpecIso k (ULift (Fin 1))).hom ≫ D.isogeny) D.isogeny
      ((splitTorusOverSpecIso k (ULift (Fin 1))).inv_hom_id_assoc D.isogeny)
  · exact schemeStackMap_comp_grp_eq (𝟙 Tgrp) D.isogeny D.isogeny (Category.id_comp D.isogeny)
  · exact splitTorus_cell_eq_of_unit Y actY (Z := D.space.toStackOver) D.space.isDM.1 D.space.isDM.2.1
  · with_reducible exact R.moving.restrictedDescentIso_eq D
  · exact R.descent_restricted
  · with_reducible exact hδ
  · exact hdZ
  · with_reducible exact hdW

end HodgeAtoms
