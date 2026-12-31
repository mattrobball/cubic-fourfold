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

/-- **The two restrictions of the obstruction theory to a component.** Let `Y` be a closed substack
of the fixed stack which maps to the closed substack `Z` of the ambient stack. The restriction of the
obstruction complex to `Y` through the fixed stack is equivariantly isomorphic to its restriction
through `Z`, and the isomorphism identifies the two restricted arrows to the cotangent complex. -/
theorem exists_restriction_comparison
    (C : RelativeDmCotangentPresentation (Fₛ).toBase)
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
      (dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E; dZ, dW)) :
    let ψF := dmTruncatedPullback (X := (Fₛ).X) (Y := Y.toStackOver.X)
        und(b) hFₛ Y.isDM.1 ((eqToIso D.restrictedComplex_spec).hom ≫
          dmTruncatedPullback (X := D.space.toStackOver.X) (Y := (Fₛ).X)
        D.underlyingInclusion.left D.space.isDM.1 hFₛ D.theory.phi ≫
          (DerivedCategory.TStructure.t.truncGE (-1)).map
            (RelativeDmCotangentDescent (X := D.space.toStackOver.X) (X' := (Fₛ).X)
              D.space.isDM.1 hFₛ hSₖ hSₖ D.space.toStackOver.toBase (Fₛ).toBase
              D.underlyingInclusion.left (𝟙 (schemeStack Sₖ).toSchPseudofunctor)
              (eqToIso (Over.w D.underlyingInclusion) ≪≫
                  (Pseudofunctor.StrongTrans.rightUnitor (Fₛ).toBase).symm)
              D.theory.presentation C).val) ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent (X := (Fₛ).X) (X' := Y.toStackOver.X)
              hFₛ Y.isDM.1 hSₖ hSₖ (D.fixed).toStackOver.toBase
            (Y).toStackOver.toBase und(b) (𝟙 (schemeStack Sₖ).toSchPseudofunctor) cellY C CY).val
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
    ∃ κ : (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj D.restrictedComplex ≅
        (dmStackDerivedPullback und(w) Z.isDM.1 Y.isDM.1).obj
          ((dmStackDerivedPullback und(g) D.ambient.isDM.1 Z.isDM.1).obj D.theory.E),
      κ.hom ≫ ψW = ψF ∧
      ∀ δ : Desc(Y, actY, (dmStackDerivedPullback und(b) hFₛ Y.isDM.1).obj D.restrictedComplex),
        RestrF(b; Y; actY; D.restrictedComplex; R.moving.descent, δ) →
        IsEquivariantDerivedHom Y.isDM.1 actY δ dW κ.hom := by
  intro ψF ψZ ψW
  let j := (coherentActionUnderlyingMap Tgrp Y.stack Y.action D.fixed.stack D.fixed.action b).left
  let i := D.underlyingInclusion.left
  let M := coherentActionUnderlyingMap Tgrp Y.stack Y.action D.ambient.stack D.ambient.action
    (b ≫ D.equivariantInclusion)
  let m := M.left
  obtain ⟨c₀⟩ := coherentActionUnderlyingMap_comp_iso Tgrp Y.stack D.fixed.stack D.ambient.stack
    Y.action D.fixed.action D.ambient.action b D.equivariantInclusion _ (Iso.refl _)
  obtain ⟨d⟩ := coherentActionUnderlyingMap_comp_iso Tgrp Y.stack Z.stack D.ambient.stack
    Y.action Z.action D.ambient.action w g _ cw
  have c : @Iso _ Pseudofunctor.StrongTrans.homCategory (j.vcomp i) m := by
    unfold i
    rw [D.underlyingInclusion_spec]
    exact c₀
  let cm : (m ≫ D.space.toStackOver.toBase :
      Y.toStackOver.X.toSchPseudofunctor ⟶ (schemeStack Sₖ).toSchPseudofunctor) ≅
      Y.toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor :=
    eqToIso (Over.w M) ≪≫ (Pseudofunctor.StrongTrans.rightUnitor Y.toStackOver.toBase).symm
  let ci : (i ≫ D.space.toStackOver.toBase :
      D.fixed.toStackOver.X.toSchPseudofunctor ⟶ (schemeStack Sₖ).toSchPseudofunctor) ≅
      D.fixed.toStackOver.toBase ≫ 𝟙 (schemeStack Sₖ).toSchPseudofunctor :=
    eqToIso (Over.w D.underlyingInclusion) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor (Fₛ).toBase).symm
  let left := restrictionComparison j i m c D.space.isDM.1 hFₛ Y.isDM.1 D.theory.E ≪≫
    (dmStackDerivedPullback j hFₛ Y.isDM.1).mapIso (eqToIso D.restrictedComplex_spec).symm
  let right := restrictionComparison und(w) und(g) m d D.space.isDM.1 Z.isDM.1 Y.isDM.1 D.theory.E
  refine ⟨left.symm ≪≫ right, ?_, ?_⟩
  · exact truncatedArrow_restrict_square_explicit
      (X := D.space.toStackOver.X) (L := (Fₛ).X) (F := Y.toStackOver.X) (Z := Z.toStackOver.X)
      (x := D.space.toStackOver.toBase) (l := (Fₛ).toBase)
      (f := Y.toStackOver.toBase) (z := Z.toStackOver.toBase)
      (E := D.theory.E) (V := D.restrictedComplex)
      D.space.isDM.1 hFₛ Y.isDM.1 hSₖ j i m c ci cellY cm D.theory.presentation C CY
      D.theory.phi (eqToIso D.restrictedComplex_spec) Z.isDM.1 CZ und(w) und(g) cellZ cellW d
  exact restrictionComparison_fixed_equivariant R (Y := Y) (Z := Z) b g w m c d
    (actY := actY) (actZ := actZ) dZ hdZ dW hdW

end HodgeAtoms
