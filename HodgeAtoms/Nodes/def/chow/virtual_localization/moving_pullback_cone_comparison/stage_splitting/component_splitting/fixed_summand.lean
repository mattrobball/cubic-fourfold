module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.has_splitting

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.fixed_descent

import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.split_rigidity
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

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (D.fixed.toStackOver)
local notation "hFₛ" => (D.inclusion.isDM.1)

local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)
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
  @IsRestrictedActionGroupoidIso (Y).toStackOver.X (Fₛ).X
    (groupSchemeActionProduct (Grp.X Tgrp) (Y).toStackOver).X
    (groupSchemeActionProduct (Grp.X Tₛ) Fₛ).X
    (schemeStack (Grp.X Tgrp).left) (schemeStack (Grp.X Tₛ).left) f
    (schemeStackMap (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left)
    (actFst (G := Grp.X Tₛ) (Fₛ).toBase) (actFst (G := Grp.X Tgrp) (Y).toStackOver.toBase)
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tₛ) Fₛ) (aₛ).smul
    (groupSchemeActionProjectionPseudofunctor (Grp.X Tgrp) (Y).toStackOver) (actY).smul
    hFₛ (Y).isDM.1 (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1) K
    (EquivariantActionGroupoidDescent.descentIso δ) (EquivariantActionGroupoidDescent.descentIso δ')

/-- Along an equivariant map to the fixed stack, a splitting into a fixed part
and a part killed by the arrow induces a splitting after equivariant comparison. -/
theorem dmEquivariantFixedSummand
    {Y : AffineEquivariantDMStack k 1} (b : Y.action.action ⟶ D.fixed.action.action)
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hactY : DmActionRealizesCoherentAction (X := Y.stack) actY Y.action)
    (K A B L : DerivedCategory (DifferentialStackModules (Fₛ).X))
    (E M : DerivedCategory (DifferentialStackModules Y.toStackOver.X))
    (d : DescF(K)) (dA : DescF(A)) (dB : DescF(B))
    (v : A ⟶ K) (w : B ⟶ K) (s : IsIso (biprod.desc v w))
    (hv : IsEquivariantDerivedHom hFₛ aₛ dA d v)
    (hw : IsEquivariantDerivedHom hFₛ aₛ dB d w)
    (dW : Desc(Y, actY, E)) (ψ : E ⟶ M)
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
    (χ : A ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L)
    (hi : χ = v ≫ φ) (hj : w ≫ φ = 0) :
    let j : StackInGroupoids.Hom Y.toStackOver.X (Fₛ).X :=
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action D.fixed.stack D.fixed.action b).left
    let P := @dmStackDerivedPullback (Fₛ).X Y.toStackOver.X j hFₛ Y.isDM.1
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    ∀ (u : (DerivedCategory.TStructure.t.truncGE (-1)).obj (P.obj L) ⟶ M)
      (dY : Desc(Y, actY, P.obj A)), RestrF(j; Y; actY; A; dA, dY) →
    (∃ κ : P.obj K ≅ E, κ.hom ≫ ψ = dmTruncatedPullback j hFₛ Y.isDM.1 φ ≫ u ∧
      ∀ δ : Desc(Y, actY, P.obj K), RestrF(j; Y; actY; K; d, δ) →
        IsEquivariantDerivedHom Y.isDM.1 actY δ dW κ.hom) →
    HasEquivariantComponentSplitting (D := D) (Y := Y) actY j A B E M dB dY dW ψ
      (dmTruncatedPullback j hFₛ Y.isDM.1 χ ≫ u) := by
  intro j P u dY hdY square
  refine dmEquivariantStageSummand (G := Grp.X Tgrp) (H := Grp.X Tₛ)
    (X := Fₛ) (F := Y.toStackOver) hFₛ Y.isDM.1 aₛ actY
    (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionProduct_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ)
    (groupSchemeActionTriple_isDeligneMumford Tgrp Y.toStackOver Y.isDM.1)
    j (schemeStackMap (splitTorusOverSpecIso k (ULift (Fin 1))).inv.hom.hom.left)
    (splitTorus_cell_eq_of_unit Y actY (Z := Fₛ) hFₛ D.inclusion.isDM.2.1)
    (E := K) (A := A) (B := B) (L := L) (D := E) (M := M)
    d dA dB v w s hv hw dW ψ (φ := φ) (χ := χ) hi hj u dY hdY ?_ ?_ square
  · exact exists_restrictedFixedDescent (D := D) (Y := Y) b hactY (K := K) d
  · exact exists_restrictedFixedDescent (D := D) (Y := Y) b hactY (K := B) dB

end HodgeAtoms
