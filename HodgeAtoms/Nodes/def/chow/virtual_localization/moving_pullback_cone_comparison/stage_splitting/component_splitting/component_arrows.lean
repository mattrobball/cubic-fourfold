module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.has_splitting

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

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

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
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


/-- After restricting to a component, every equivariant comparison with the restriction
of φ carries a splitting with fixed arrow χ and moving part B. -/
abbrev HasComponentRestrictionSplitting
    (C : RelativeDmCotangentPresentation (Fₛ).toBase)
    {Y : AffineEquivariantDMStack k 1} (b : Y.action.action ⟶ D.fixed.action.action)
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (CY : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    (K A B : DerivedCategory (DifferentialStackModules (Fₛ).X))
    (dK : DescF(K)) (d : DescF(A)) (dB : DescF(B))
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hFₛ hSₖ))
    (χ : A ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hFₛ hSₖ)) : Prop :=
    let j : StackInGroupoids.Hom Y.toStackOver.X (Fₛ).X :=
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action D.fixed.stack D.fixed.action b).left
    let P := @dmStackDerivedPullback (Fₛ).X Y.toStackOver.X j hFₛ Y.isDM.1
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    ∀ (cellY : (j ≫ (Fₛ).toBase : (Y).toStackOver.X.toSchPseudofunctor ⟶
        (schemeStack Sₖ).toSchPseudofunctor) ≅
      (Y).toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor)
    (dY : Desc(Y, actY, P.obj A))
    (_hdY : RestrF(j; Y; actY; A; d, dY))
    {E : DerivedCategory (DifferentialStackModules Y.toStackOver.X)}
    (dW : Desc(Y, actY, E))
    {ψW : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CY.cotangentObject Y.isDM.1 hSₖ)},
    let u := (DerivedCategory.TStructure.t.truncGE (-1)).map
      (RelativeDmCotangentDescent (X := (Fₛ).X) (X' := Y.toStackOver.X) hFₛ Y.isDM.1 hSₖ hSₖ (Fₛ).toBase
        Y.toStackOver.toBase j (𝟙 (schemeStack Sₖ).toSchPseudofunctor) cellY C CY).val
    let ψall := dmTruncatedPullback (X := (Fₛ).X) (Y := Y.toStackOver.X) j hFₛ Y.isDM.1 φ ≫ u
    (
    ∃ κ : P.obj K ≅
        E,
      κ.hom ≫ ψW = ψall ∧
      ∀ δ : Desc(Y, actY, P.obj K),
        RestrF(j; Y; actY; K; dK, δ) →
        IsEquivariantDerivedHom Y.isDM.1 actY δ dW κ.hom) →
    let ψF := dmTruncatedPullback (X := (Fₛ).X) (Y := Y.toStackOver.X) j hFₛ Y.isDM.1 χ ≫ u
    HasEquivariantComponentSplitting (D := D) (Y := Y) actY j A
      B E
      ((DerivedCategory.TStructure.t.truncGE (-1)).obj (CY.cotangentObject Y.isDM.1 hSₖ))
      dB dY dW ψW ψF

/-- Pullback and cotangent descent preserve the splitting of an arrow that kills
the moving summand. -/
theorem componentSplitting_of_arrows
    (C : RelativeDmCotangentPresentation (Fₛ).toBase)
    {Y : AffineEquivariantDMStack k 1} (b : Y.action.action ⟶ D.fixed.action.action)
    {actY : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (CY : RelativeDmCotangentPresentation Y.toStackOver.toBase)
    (K A B : DerivedCategory (DifferentialStackModules (Fₛ).X))
    (dK : DescF(K)) (d : DescF(A)) (dB : DescF(B))
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hFₛ hSₖ))
    (χ : A ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hFₛ hSₖ))
    (hactY : DmActionRealizesCoherentAction (X := Y.stack) actY Y.action)
    (v : A ⟶ K) (w : B ⟶ K) (s : IsIso (biprod.desc v w))
    (hv : IsEquivariantDerivedHom hFₛ aₛ d dK v)
    (hw : IsEquivariantDerivedHom hFₛ aₛ dB dK w)
    (hi : χ = v ≫ φ) (hj : w ≫ φ = 0) :
    HasComponentRestrictionSplitting (D := D) (Y := Y) C b (actY := actY) CY K A B dK d dB φ χ := by
  unfold HasComponentRestrictionSplitting
  intro j P cellY dY hdY E dW ψW u ψall square ψF
  exact dmEquivariantFixedSummand (D := D) (Y := Y) b (actY := actY) hactY
    K A B (C.cotangentObject hFₛ hSₖ)
    E ((DerivedCategory.TStructure.t.truncGE (-1)).obj (CY.cotangentObject Y.isDM.1 hSₖ))
    dK d dB v w s hv hw dW ψW φ χ hi hj u dY hdY square

end HodgeAtoms
