module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
public import HodgeAtoms.Nodes.def.chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "T" => Grp.X Tgrp

/-- Apply ordinary refined Gysin for the given square and push its output forward
along a specified proper map from the 2-fibre product. -/
def refinedGysinProperTransport
    {X' X V U : StackOver S}
    (immersion : StackOver.Hom X' X) (test : StackOver.Hom V X)
    (comparison : StackOver.Hom (StackOver.twoFibreProduct test immersion) U)
    (hX' : IsSeparatedDMFiniteType X') (hX : IsSeparatedDMFiniteType X)
    (hV : IsSeparatedDMFiniteType V)
    (d : ℕ) (hReg : IsStackRegularClosedImmersionOfCodimension d immersion.left)
    (hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct test immersion))
    (hU : IsSeparatedDMFiniteType U) (hProper : IsProperMorphismDMStacks hP hU comparison)
    (degree : ℤ) : rationalChowGroup V.X degree →ₗ[ℚ] rationalChowGroup U.X (degree - (d : ℤ)) :=
  (chowProperPushforward k (degree - (d : ℤ)) hP hU comparison hProper).comp
    (refinedGysin hX' hX hV immersion test d hReg degree)

/-- The induced mixed immersion, test map, and projection of the chosen fibre product,
all over the classifying map of the fixed pair. -/
def equivariantChowMixedGysinMaps (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action) (g : Z.action.action ⟶ Y.action.action)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    {i : ℤ} (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension) :
    let MY' := aZ.mixed (stackActionQuotientForget Tgrp Y'.stack Y'.action)
    let MY := aZ.mixed (stackActionQuotientForget Tgrp Y.stack Y.action)
    let MZ := aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)
    let MW := aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)
    StackOver.Hom MY' MY × StackOver.Hom MZ MY × StackOver.Hom MW MZ :=
  ⟨stackActionMixedQuotientMapAlong Tgrp Y'.stack Y'.action aZ.classifying Y.stack Y.action j,
    stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action aZ.classifying Y.stack Y.action g,
    stackActionMixedQuotientMapAlong Tgrp W.stack W.action aZ.classifying Z.stack Z.action
      (coherentActionFibreProjection (yonedaGrp.obj Tgrp) g j α)⟩

/-- Mixed functoriality supplies the hypotheses of ordinary Gysin and the proper transport
along the constructed equivalence. -/
theorem equivariantChowMixedGysinMaps_properties (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ)
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension) :
    let maps := equivariantChowMixedGysinMaps Y' Y Z W j g α aZ
    RefinedGysinTransportFacts maps.1 maps.2.1 maps.2.2 d := by
  obtain ⟨hMY', hMY, -, -, -, hReg, hFibre, -⟩ :=
    equivariantChow_mixedFunctoriality aZ.pair aZ.classifying aZ.classifies
      Y'.stack Y.stack Y'.action Y.action Y'.isDM Y.isDM j
  have hMZ : IsSeparatedDMFiniteType
      (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)) :=
    (equivariantChow_mixedFunctoriality aZ.pair aZ.classifying aZ.classifies
      Z.stack Y.stack Z.action Y.action Z.isDM Y.isDM g).1
  have hMW : IsSeparatedDMFiniteType
      (aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)) :=
    (equivariantChow_mixedFunctoriality aZ.pair aZ.classifying aZ.classifies
      W.stack Z.stack W.action Z.action W.isDM Z.isDM
      (coherentActionFibreProjection (yonedaGrp.obj Tgrp) g j α)).1
  obtain ⟨hProj, hProperClause⟩ :=
    hFibre Z.stack W.stack Z.action W.action g α hFib d hj
  refine ⟨hMY', hMY, hMZ, hReg d hj, hProj, ?_, hMW, ?_⟩
  · exact twoFibreProduct_dmFiniteType hMY' hMY hMZ _ _
  · exact representableProperDM_morphism _ _ _ (hProperClause hProj).2.1

/-- Refined Gysin on the canonical mixed square followed by transport to the
mixed space of the specified equivariant fibre product. -/
def equivariantChowMixedRefinedGysin (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ)
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension) (degree : ℤ) :
    rationalChowGroup (aZ.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)).X degree →ₗ[ℚ]
      rationalChowGroup (aZ.mixed (stackActionQuotientForget Tgrp W.stack W.action)).X (degree - (d : ℤ)) := by
  let maps := equivariantChowMixedGysinMaps Y' Y Z W j g α aZ
  have hMixed := equivariantChowMixedGysinMaps_properties Y' Y Z W j g d hj α hFib i aZ
  let e := StackOver.twoFibreProductTransport
    (StackOver.twoFibreProductFst maps.2.1 maps.1) maps.2.2 hMixed.projectionEquiv
  exact refinedGysinProperTransport
    maps.1 maps.2.1 e hMixed.immersionSourceDM hMixed.immersionTargetDM hMixed.testDM
    d hMixed.regular hMixed.productDM hMixed.transportedDM hMixed.proper degree

/-- At a specified common stable pair, define the equivariant refined Gysin map by evaluating
the input on the mixed space for `Z`, applying ordinary refined Gysin to the induced mixed square,
transporting along the mixed-space fibre-product equivalence, and applying inverse evaluation on
`W`. -/
def equivariantChowRefinedGysinAtStablePair (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (stable : W.toStackOver.chowDimension - (i - (d : ℤ)) < (aZ.codim : ℤ)) :
    EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup W (i - (d : ℤ)) := by
  let aW : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) W.toStackOver.chowDimension :=
    ⟨aZ.codim, stable, aZ.pair, aZ.classifying, aZ.classifies⟩
  let gys := equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i aZ
    (i + aZ.pair.dimension - r)
  have hdeg : i + aZ.pair.dimension - r - (d : ℤ) = i - (d : ℤ) + aW.pair.dimension - r := by
    change _ = i - (d : ℤ) + (aZ.pair.dimension : ℤ) - (r : ℤ)
    ring
  exact (equivariantChowEval W (i - (d : ℤ)) hW aW).symm.toLinearMap.comp
    ((rationalChowReindex hdeg).comp
      (gys.comp (equivariantChowEval Z i hZ aZ).toLinearMap))

/-- For the equivariant test square `W ≃ Z ×_Y Y′`, the degree-lowering rational Gysin map
is zero when `Z` or `W` has no geometric points. Otherwise use a single Edidin–Graham pair
stable in degree `i` on `Z` and degree `i - d` on `W`. Evaluate on the mixed space of `Z`,
apply ordinary refined Gysin on the induced mixed square, transport through the equivalence
induced by the specified fibre-product identification, and apply inverse evaluation on `W`.
Agreement for every pair satisfying both stability conditions is expressed by
`equivariantChowRefinedGysin_atAnyStablePair`. -/
@[blueprint "equivariant_chow_refined_gysin"]
def equivariantChowRefinedGysin (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ) :
    EquivariantChowGroup Z i →ₗ[ℚ] EquivariantChowGroup W (i - (d : ℤ)) := by
  classical
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  · by_cases hW : Nonempty (GeometricPoint W.toStackOver.X)
    · let inputBound := Z.toStackOver.chowDimension - i
      let outputBound := W.toStackOver.chowDimension - (i - (d : ℤ))
      let c : ℕ := (max inputBound outputBound + 1).toNat
      have hcZ : inputBound < (c : ℤ) := by omega
      have hcW : outputBound < (c : ℤ) := by omega
      let aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension :=
        mkStandardStablePair i Z.toStackOver.chowDimension c hcZ
      exact equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW aZ hcW
    · exact 0
  · exact 0


end HodgeAtoms.Stack
