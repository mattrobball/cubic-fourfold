module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin

import HodgeAtoms.Nodes.def.chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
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

theorem egGysin_reindex {X Y : StackInGroupoids.{u}} (φ : ℤ → ℤ)
    (M : ∀ n, rationalChowGroup X n →ₗ[ℚ] rationalChowGroup Y (φ n))
    {a b : ℤ} (e : a = b) (z : rationalChowGroup X a) :
    M b (rationalChowReindex e z) = rationalChowReindex (congrArg φ e) (M a z) := by
  subst e
  rw [rationalChowReindex_rfl, rationalChowReindex_rfl]

attribute [local irreducible] rationalChowFlatPullback in
@[blueprint "HodgeAtoms.Stack.equivariantChowRefinedGysinAtStablePair_independent"]
theorem equivariantChowRefinedGysinAtStablePair_independent (Y' Y Z W : AffineEquivariantDMStack k r)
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
    (a b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (sa : W.toStackOver.chowDimension - (i - (d : ℤ)) < (a.codim : ℤ))
    (sb : W.toStackOver.chowDimension - (i - (d : ℤ)) < (b.codim : ℤ))
    (h :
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
          (equivariantChowMixedRefinedGysin Y' Y Z W j g d hj α hFib i b n z)))) :
    equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW a sa =
    equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW b sb := by
  let A : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) W.toStackOver.chowDimension :=
    ⟨a.codim, sa, a.pair, a.classifying, a.classifies⟩
  let B : EdidinGrahamStablePair (K := k) r (i - (d : ℤ)) W.toStackOver.chowDimension :=
    ⟨b.codim, sb, b.pair, b.classifying, b.classifies⟩
  let zc := Z.comparisons i
  let wc := W.comparisons (i - (d : ℤ))
  obtain ⟨M,ha,hb⟩ := h
  apply LinearMap.ext
  intro z
  let w := equivariantChowRefinedGysinAtStablePair Y' Y Z W j g d hj α hFib i hZ hW b sb z
  apply (equivariantChowEval W (i - d) hW A).injective
  apply ((egPairPullbacksBijective r W.stack W.action W.isDM (i - d) wc hW).1 A B).injective
  have hw : wc.fstPullback A B (equivariantChowEval W (i - d) hW A w) =
      wc.sndPullback A B (equivariantChowEval W (i - d) hW B w) := by
    have hw' : w.val ∈ edidinGrahamEquivariantChowGroup wc :=
      (equivariantChowGroup_eq_of_nonempty W (i - d) hW).le w.property
    exact hw' A B
  have hz : zc.fstPullback a b (equivariantChowEval Z i hZ a z) =
      zc.sndPullback a b (equivariantChowEval Z i hZ b z) := by
    have hz' : z.val ∈ edidinGrahamEquivariantChowGroup zc :=
      (equivariantChowGroup_eq_of_nonempty Z i hZ).le z.property
    exact hz' a b
  rw [zc.fstPullback_def, zc.sndPullback_def, LinearMap.comp_apply] at hz
  have H := congrArg (M (i + a.pair.dimension - r + b.pair.dimension)) hz
  erw [egGysin_reindex (· - (d : ℤ)) M, ha, hb, rationalChowReindex_trans] at H
  have e : i + (a.pair.dimension : ℤ) - r + b.pair.dimension - d =
      i - (d : ℤ) + a.pair.dimension - r + b.pair.dimension := by omega
  have H' := congrArg (rationalChowReindex (X := (a.common b quot(W)).X) e) H
  erw [rationalChowReindex_trans, rationalChowReindex_trans] at H'
  dsimp only [w] at hw
  dsimp only
  have ea := equivariantChowRefinedGysinAtStablePair_eval Y' Y Z W j g d hj α hFib i hZ hW a sa z
  have eb := equivariantChowRefinedGysinAtStablePair_eval Y' Y Z W j g d hj α hFib i hZ hW b sb z
  refine Eq.trans ?_ hw.symm
  refine (congrArg (wc.fstPullback A B) ea).trans (Eq.trans ?_ (congrArg (wc.sndPullback A B) eb).symm)
  erw [
    wc.fstPullback_def, wc.sndPullback_def]
  conv_rhs => erw [LinearMap.comp_apply]
  erw [egGysin_reindex (· + (b.pair.dimension : ℤ))
        (rationalChowFlatPullback (wc.comparisonDM A B) (wc.mixedDM A)
          (A.commonFst B quot(W)) (wc.fstFlat A B) b.pair.dimension (wc.fstDim A B)),
      egGysin_reindex (· + (a.pair.dimension : ℤ))
        (rationalChowFlatPullback (wc.comparisonDM A B) (wc.mixedDM B)
          (A.commonSnd B quot(W)) (wc.sndFlat A B) a.pair.dimension (wc.sndDim A B)),
      rationalChowReindex_trans]
  exact H'

end HodgeAtoms.Stack
