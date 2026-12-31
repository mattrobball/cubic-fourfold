module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.component_arrows

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow.arrow_slice.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.weight_sum

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.fixed_summand
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_arrow
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)
local notation "DescF(" K ")" =>
  EquivariantActionGroupoidDescent Sₖ (Grp.X Tₛ) hFₛ aₛ K
    (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)

local notation "φ₀(" C₀ ")" => (eqToIso
        (C := DerivedCategory (DifferentialStackModules (Fₛ).X))
        (X := D.restrictedComplex)
        (Y := (dmStackDerivedPullback (X := D.space.toStackOver.X) (X' := (Fₛ).X)
          D.underlyingInclusion.left D.space.isDM.1 hFₛ).obj D.theory.E) D.restrictedComplex_spec).hom ≫
      dmTruncatedPullback (X := D.space.toStackOver.X) (Y := (Fₛ).X)
        D.underlyingInclusion.left D.space.isDM.1 hFₛ D.theory.phi ≫
      ((DerivedCategory.TStructure.t (C := DifferentialStackModules (Fₛ).X)).truncGE (-1)).map
        (RelativeDmCotangentDescent (X := D.space.toStackOver.X) (X' := (Fₛ).X)
          D.space.isDM.1 hFₛ hSₖ hSₖ D.space.toStackOver.toBase (Fₛ).toBase
          D.underlyingInclusion.left (𝟙 (schemeStack Sₖ).toSchPseudofunctor)
          (eqToIso (Over.w D.underlyingInclusion) ≪≫
            (Pseudofunctor.StrongTrans.rightUnitor (Fₛ).toBase).symm)
          D.theory.presentation C₀).val

/-- Transport the fixed and moving summands to an equivariantly identified restriction. -/
theorem exists_component_splitting
    (C : RelativeDmCotangentPresentation (Fₛ).toBase) (d : DescF((Wₛ).summand 1))
    (hd : IsEquivariantDerivedHom (X := (Fₛ).X) (toBase := (Fₛ).toBase)
      (G := Grp.X Tₛ) (K₁ := (Wₛ).summand 1) (K₂ := D.restrictedComplex)
      hFₛ aₛ d R.moving.descent ((Wₛ).split 1).i)
    {Y : AffineEquivariantDMStack k 1} (b : Y.action.action ⟶ D.fixed.action.action)
    -- the theory on `Y`
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hactY : DmActionRealizesCoherentAction (X := Y.stack) actY Y.action)
    (CY : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    :
    HasComponentRestrictionSplitting (D := D) (Y := Y) C b (actY := actY) CY
      D.restrictedComplex ((Wₛ).summand 1) (Wₛ).movingCoproduct.cocone.pt
      R.moving.descent d R.moving.movingDescent (φ₀(C)) (fixedObstructionArrow R C) := by
  have hs := splitTorusWeightSummands_biprod_desc_isIso (F := D.inclusion.stack) (hF := hFₛ)
    (K := D.restrictedComplex) (δ := R.moving.descent) (Wₛ)
  have hw := R.moving.movingIncl_equivariant
  have hi := fixedObstructionArrow_eq_slice R C
  have hj := R.movingIncl_comp_restrictedArrow C
  have transfer := componentSplitting_of_arrows (D := D) (Y := Y) C b (actY := actY) CY
    D.restrictedComplex ((Wₛ).summand 1) (Wₛ).movingCoproduct.cocone.pt
    R.moving.descent d R.moving.movingDescent (φ₀(C)) (fixedObstructionArrow R C)
    hactY ((Wₛ).split 1).i (Wₛ).movingIncl
  have split := transfer hs
  have equiv := split hd hw
  with_reducible exact equiv hi hj

end HodgeAtoms
