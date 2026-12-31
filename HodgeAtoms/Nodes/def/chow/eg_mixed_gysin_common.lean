module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin

import HodgeAtoms.Nodes.def.chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.eg_gysin_common
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.flat_centre
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.transported
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.mixed_gysin.api
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
public section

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
set_option quotPrecheck false
local notation "quot(" X ")" => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "mix(" X "," Y "," f "," a ")" =>
  stackActionMixedQuotientMapAlong Tgrp (X).stack (X).action (a).classifying (Y).stack (Y).action f

@[blueprint "HodgeAtoms.Stack.egMixedGysin_common"]
theorem egMixedGysin_common (Y' Y Z W : AffineEquivariantDMStack k r)
    (j : Y'.action.action ⟶ Y.action.action)
    (g : Z.action.action ⟶ Y.action.action)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap Tgrp Y'.stack Y'.action Y.stack Y.action j).left)
    (α : W.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) g j)
    (hFib : ∀ x, (α.app x).toFunctor.IsEquivalence)
    (i : ℤ)
    (a b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (sa : W.toStackOver.chowDimension - (i - (d : ℤ)) < (a.codim : ℤ))
    (sb : W.toStackOver.chowDimension - (i - (d : ℤ)) < (b.codim : ℤ)) :
    let A : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) W.toStackOver.chowDimension :=
      ⟨a.codim, sa, a.pair, a.classifying, a.classifies⟩
    let B : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) W.toStackOver.chowDimension :=
      ⟨b.codim, sb, b.pair, b.classifying, b.classifies⟩
    let zc := Z.comparisons i
    let wc := W.comparisons (i - (d : ℤ))
    ∃ M : ∀ n : ℤ, rationalChowGroup (a.common b quot(Z)).X n →ₗ[ℚ]
      rationalChowGroup (a.common b quot(W)).X (n - d),
    (∀ (n : ℤ) (z : rationalChowGroup (a.mixed quot(Z)).X n),
      M (n + b.pair.dimension)
        (rationalChowFlatPullback (zc.comparisonDM a b) (zc.mixedDM a)
          (a.commonFst b quot(Z)) (zc.fstFlat a b) b.pair.dimension (zc.fstDim a b) n z) =
      rationalChowReindex (show n - (d : ℤ) + b.pair.dimension = n + b.pair.dimension - d by omega)
        (rationalChowFlatPullback (wc.comparisonDM A B) (wc.mixedDM A)
          (A.commonFst B quot(W)) (wc.fstFlat A B) b.pair.dimension (wc.fstDim A B) (n - d)
          (equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i a n z))) ∧
    (∀ (n : ℤ) (z : rationalChowGroup (b.mixed quot(Z)).X n),
      M (n + a.pair.dimension)
        (rationalChowFlatPullback (zc.comparisonDM a b) (zc.mixedDM b)
          (a.commonSnd b quot(Z)) (zc.sndFlat a b) a.pair.dimension (zc.sndDim a b) n z) =
      rationalChowReindex (show n - (d : ℤ) + a.pair.dimension = n + a.pair.dimension - d by omega)
        (rationalChowFlatPullback (wc.comparisonDM A B) (wc.mixedDM B)
          (A.commonSnd B quot(W)) (wc.sndFlat A B) a.pair.dimension (wc.sndDim A B) (n - d)
          (equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i b n z))) := by
  intro A B zc wc
  let p := coherentActionFibreProjection (yonedaGrp.obj Tgrp) g j α
  obtain ⟨hY'a,hYa,hZa,hja,_,hWa,ea,hea,hfa,hcoa,ha⟩ :=
    equivariantChowMixedRefinedGysin_equiv Y' Y Z W j g d hj α hFib i a
  obtain ⟨hY'b,hYb,hZb,hjb,_,hWb,eb,heb,hfb,hcob,hb⟩ :=
    equivariantChowMixedRefinedGysin_equiv Y' Y Z W j g d hj α hFib i b
  obtain ⟨hYc,hva,hla,hvb,hlb,hsm⟩ := egCommonFacts Y a b
  obtain ⟨hY'c,-⟩ := egCommonFacts Y' a b
  obtain ⟨hZc,hpa,hna,hpb,hnb,-⟩ := egCommonFacts Z a b
  obtain ⟨hWc,hra,hma,hrb,hmb,-⟩ := egCommonFacts W a b
  obtain ⟨J,hJa,hJb⟩ := egCommonMapSquares Y' Y j a b
  obtain ⟨G,hGa,hGb⟩ := egCommonMapSquares Z Y g a b
  obtain ⟨P,hPa,hPb⟩ := egCommonMapSquares W Z p a b
  have hJ := egCommonRegular hYc mix(Y',Y,j,a) J (a.commonFst b quot(Y))
    (a.commonFst b quot(Y')) hja hsm hJa
  obtain ⟨e,he,hf,hco⟩ := refinedGysin_flat_centre
      hY'a hYa hY'c hYc hZa hZc hWa hWc
      mix(Y',Y,j,a) J mix(Z,Y,g,a) G d (a.commonFst b quot(Z))
      (a.commonFst b quot(Y)) (a.commonFst b quot(Y')) hva b.pair.dimension hla hJa
      ⟨hGa.twoCell.some.symm⟩ hja hJ hpa b.pair.dimension hna
      (a.commonFst b quot(W)) hra hma P mix(W,Z,p,a) hPa ea hfa hea hcoa
  refine ⟨fun n => (chowProperPushforward k (n - d)
    (twoFibreProduct_dmFiniteType hY'c hYc hZc J G) hWc e he).comp
      (refinedGysin hY'c hYc hZc J G d hJ n), ?_, ?_⟩
  · intro n x
    rw [ha n]
    exact refinedGysin_flat_transport
      hY'a hYa hY'c hYc hZa hZc hWa hWc
      mix(Y',Y,j,a) J mix(Z,Y,g,a) G d (a.commonFst b quot(Z))
      (a.commonFst b quot(Y)) (a.commonFst b quot(Y')) hva b.pair.dimension hla hJa
      ⟨hGa.twoCell.some.symm⟩ hja hJ hpa b.pair.dimension hna
      (a.commonFst b quot(W)) hra hma P mix(W,Z,p,a) hPa
      e ea hf hfa he hea hco hcoa n x
  · intro n x
    rw [hb n]
    exact refinedGysin_flat_transport
      hY'b hYb hY'c hYc hZb hZc hWb hWc
      mix(Y',Y,j,b) J mix(Z,Y,g,b) G d (a.commonSnd b quot(Z))
      (a.commonSnd b quot(Y)) (a.commonSnd b quot(Y')) hvb a.pair.dimension hlb hJb
      ⟨hGb.twoCell.some.symm⟩ hjb hJ hpb a.pair.dimension hnb
      (a.commonSnd b quot(W)) hrb hmb P mix(W,Z,p,b) hPb
      e eb hf hfb he heb hco hcob n x

end HodgeAtoms.Stack
