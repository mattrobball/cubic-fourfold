module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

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

/-- An arrow on Y splits equivariantly into the given fixed arrow and a zero
arrow on the restriction of B. The moving descent must itself be restricted. -/
abbrev HasEquivariantComponentSplitting
    {Y : AffineEquivariantDMStack k 1}
    (actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase)
    (j : StackInGroupoids.Hom Y.toStackOver.X (Fₛ).X)
    (A B : DerivedCategory (DifferentialStackModules (Fₛ).X))
    (E M : DerivedCategory (DifferentialStackModules Y.toStackOver.X))
    (dB : DescF(B))
    (dY : Desc(Y, actY, (@dmStackDerivedPullback (Fₛ).X Y.toStackOver.X j hFₛ Y.isDM.1
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj A))
    (dW : Desc(Y, actY, E)) (ψ : E ⟶ M)
    (χ : (@dmStackDerivedPullback (Fₛ).X Y.toStackOver.X j hFₛ Y.isDM.1
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj A ⟶ M) : Prop :=
  let P := @dmStackDerivedPullback (Fₛ).X Y.toStackOver.X j hFₛ Y.isDM.1
    (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
  ∃ (dM : Desc(Y, actY, P.obj B)) (_ : RestrF(j; Y; actY; B; dB, dM))
    (v' : P.obj A ⟶ E) (w' : P.obj B ⟶ E),
    IsEquivariantDerivedHom Y.isDM.1 actY dY dW v' ∧
    IsEquivariantDerivedHom Y.isDM.1 actY dM dW w' ∧
    IsIso (biprod.desc v' w') ∧ v' ≫ ψ = χ ∧ w' ≫ ψ = 0

end HodgeAtoms
