module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.stage

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.few
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Reindexing along an equality of degrees does not depend on the chosen proof of the
equality. -/
theorem rationalChowReindex_eq_proof {X : StackInGroupoids.{u}} {a b : ℤ} (e₁ e₂ : a = b)
    (z : rationalChowGroup X a) :
    rationalChowReindex e₁ z = rationalChowReindex e₂ z := by
  cases e₁
  cases e₂
  rfl

/-- Two successive reindexings of rational Chow classes equal the reindexing along the
composite equality. -/
theorem rationalChowReindex_trans_apply {X : StackInGroupoids.{u}} {a b c : ℤ}
    (e₁ : a = b) (e₂ : b = c) (z : rationalChowGroup X a) :
    rationalChowReindex e₂ (rationalChowReindex e₁ z) = rationalChowReindex (e₁.trans e₂) z := by
  cases e₁
  cases e₂
  rfl

/-- Rational Chow flat pullback commutes with reindexing along an equality of source
degrees. -/
theorem rationalChowFlatPullback_reindex {X Y : StackOver S}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsFlatMorphismDMStacks p.left) (d : ℕ)
    (hd : IsPureRelativeDimensionDMStacks p.left d) {a b : ℤ} (e : a = b)
    (z : rationalChowGroup Y.X a) :
    rationalChowFlatPullback hX hY p hp d hd b (rationalChowReindex e z) =
      rationalChowReindex (congrArg (· + (d : ℤ)) e)
        (rationalChowFlatPullback hX hY p hp d hd a z) := by
  subst e
  rfl

/-- The chosen ordinary Chern family commutes with reindexing along an equality of
degrees. -/
theorem ordinaryChernFamily_reindex {Y : StackOver S} (hY : IsSeparatedDMFiniteType Y)
    (G : StackFiniteLocallyFreeModule Y.X) (j : ℕ) {a b : ℤ} (e : a = b)
    (z : rationalChowGroup Y.X a) :
    (Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY G j b
        (rationalChowReindex e z) =
      rationalChowReindex (congrArg (· - (j : ℤ)) e)
        ((Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY G j a z) := by
  subst e
  rfl

/-- The stage Chern operation does not depend on the chosen stable pair: the two
computations agree after flat pullback to the common mixed stage (flat compatibility of
the ordinary Chern operations and invariance under carrier isomorphism), and that flat
pullback is bijective in the stable range. The carrier-isomorphism invariance `hiso` is
the fifth clause of `equivariantChernOperations_compatible`, supplied by the caller. -/
theorem stageChern_independent
    (hiso : ∀ (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y)
      (F G : StackFiniteLocallyFreeModule Y.X) (j : ℕ) (m : ℤ),
      Nonempty (F.carrier ≅ G.carrier) →
      (Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY F j m =
      (Classical.choose (equivariantChernOperations_compatible (K := k))) Y hY G j m)
    (Z : AffineEquivariantDMStack k r)
    (F : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Z.stack Z.action).X)
    (j : ℕ) (i : ℤ) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (b₁ b₂ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb₁ : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b₁.codim : ℤ))
    (hb₂ : Z.toStackOver.chowDimension - (i - (j : ℤ)) < (b₂.codim : ℤ)) :
    stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
        Z F j i hZ b₁ hb₁ =
      stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
        Z F j i hZ b₂ hb₂ := by
  have hc3 := (Classical.choose_spec (equivariantChernOperations_compatible (K := k))).2.2.1
  apply LinearMap.ext
  intro x
  have hcompat_all : ∀ (n : ℤ) (y : EquivariantChowGroup Z n)
      (a b : EdidinGrahamStablePair (K := k) r n Z.toStackOver.chowDimension),
      (Z.comparisons n).fstPullback a b (y.val a) =
        (Z.comparisons n).sndPullback a b (y.val b) := by
    intro n y a b
    have hmem : ∀ a b, (Z.comparisons n).fstPullback a b (y.val a) =
        (Z.comparisons n).sndPullback a b (y.val b) := by
      have hmem := y.property
      simp only [equivariantChowGroup_eq_of_nonempty Z n hZ] at hmem
      exact hmem
    exact hmem a b
  have hfbi : Function.Bijective ((Z.comparisons (i - (j : ℤ))).fstPullback
      ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
      ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩) := by
    obtain ⟨h, hh⟩ := equivariantChow_stableEvaluation r Z.stack Z.action Z.isDM (i - (j : ℤ))
    obtain ⟨hf, -, -⟩ := hh hZ
    exact hf _ _
  have hcompat' : ∀ y : EquivariantChowGroup Z (i - (j : ℤ)),
      (Z.comparisons (i - (j : ℤ))).fstPullback
          ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
          ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩
          (equivariantChowEval Z (i - (j : ℤ)) hZ
            ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩ y) =
        (Z.comparisons (i - (j : ℤ))).sndPullback
          ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
          ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩
          (equivariantChowEval Z (i - (j : ℤ)) hZ
            ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩ y) := by
    intro y
    rw [equivariantChowEval_apply, equivariantChowEval_apply]
    exact hcompat_all (i - (j : ℤ)) y _ _
  have hcar : Nonempty
      ((stackFiniteLocallyFree_pullback
          ((b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
          (stackFiniteLocallyFree_pullback
            ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)).carrier ≅
        (stackFiniteLocallyFree_pullback
          ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
          (stackFiniteLocallyFree_pullback
            ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)).carrier) :=
    ⟨(stackFiniteLocallyFree_pullbackCompIso _ _ F).trans
      ((pullback_carrier_iso_of_modification
          (twoFibreProductComm (b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left
            (b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F).some.symm.trans
        (stackFiniteLocallyFree_pullbackCompIso _ _ F).symm)⟩
  have hisoW : ∀ m : ℤ,
      (Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
          ((Z.comparisons i).comparisonDM b₁ b₂)
          (stackFiniteLocallyFree_pullback
            ((b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
            (stackFiniteLocallyFree_pullback
              ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j m =
        (Classical.choose (equivariantChernOperations_compatible (K := k)))
          (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
          ((Z.comparisons i).comparisonDM b₁ b₂)
          (stackFiniteLocallyFree_pullback
            ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
            (stackFiniteLocallyFree_pullback
              ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j m :=
    fun m => hiso _ _ _ _ j m hcar
  have hcommon : ∀ x : EquivariantChowGroup Z i,
      (Z.comparisons (i - (j : ℤ))).fstPullback
          ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
          ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩
          (((rationalChowReindex
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega)).comp
            ((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (b₁.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
              ((Z.comparisons i).mixedDM b₁)
              (stackFiniteLocallyFree_pullback
                ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
              (i + (b₁.pair.dimension : ℤ) - (r : ℤ))))
            (equivariantChowEval Z i hZ b₁ x)) =
        (Z.comparisons (i - (j : ℤ))).sndPullback
          ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
          ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩
          (((rationalChowReindex
              (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) by omega)).comp
            ((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (b₂.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
              ((Z.comparisons i).mixedDM b₂)
              (stackFiniteLocallyFree_pullback
                ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
              (i + (b₂.pair.dimension : ℤ) - (r : ℤ))))
            (equivariantChowEval Z i hZ b₂ x)) := by
    intro x
    rw [equivariantChowEval_apply, equivariantChowEval_apply]
    have h3₁ := hc3 (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
      (b₁.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
      ((Z.comparisons i).comparisonDM b₁ b₂)
      ((Z.comparisons i).mixedDM b₁)
      (stackFiniteLocallyFree_pullback
        ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)
      j (i + (b₁.pair.dimension : ℤ) - (r : ℤ))
      (b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
      ((Z.comparisons i).fstFlat b₁ b₂) b₂.pair.dimension ((Z.comparisons i).fstDim b₁ b₂)
    have h3₁' := congrArg (fun f => f (x.val b₁)) h3₁
    simp only [LinearMap.comp_apply] at h3₁'
    have h3₂ := hc3 (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
      (b₂.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
      ((Z.comparisons i).comparisonDM b₁ b₂)
      ((Z.comparisons i).mixedDM b₂)
      (stackFiniteLocallyFree_pullback
        ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)
      j (i + (b₂.pair.dimension : ℤ) - (r : ℤ))
      (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
      ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension ((Z.comparisons i).sndDim b₁ b₂)
    have h3₂' := congrArg (fun f => f (x.val b₂)) h3₂
    simp only [LinearMap.comp_apply] at h3₂'
    have hcompat_i' : rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
          ((Z.comparisons i).mixedDM b₁)
          (b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
          ((Z.comparisons i).fstFlat b₁ b₂) b₂.pair.dimension ((Z.comparisons i).fstDim b₁ b₂)
          (i + (b₁.pair.dimension : ℤ) - (r : ℤ)) (x.val b₁) =
        rationalChowReindex
          (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ) =
            i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ) by ring)
          (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
            ((Z.comparisons i).mixedDM b₂)
            (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
            ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
            ((Z.comparisons i).sndDim b₁ b₂)
            (i + (b₂.pair.dimension : ℤ) - (r : ℤ)) (x.val b₂)) := by
      have h := hcompat_all i x b₁ b₂
      rw [EdidinGrahamChowComparisons.fstPullback_def,
        EdidinGrahamChowComparisons.sndPullback_def] at h
      exact h
    have stepL : (Z.comparisons (i - (j : ℤ))).fstPullback
          ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
          ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩
          ((rationalChowReindex
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
            (((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (b₁.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
              ((Z.comparisons i).mixedDM b₁)
              (stackFiniteLocallyFree_pullback
                ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
              (i + (b₁.pair.dimension : ℤ) - (r : ℤ))) (x.val b₁))) =
        rationalChowReindex
          (congrArg (· + (b₂.pair.dimension : ℤ))
            (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
              i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
          (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
            ((Z.comparisons i).mixedDM b₁)
            (b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
            ((Z.comparisons i).fstFlat b₁ b₂) b₂.pair.dimension
            ((Z.comparisons i).fstDim b₁ b₂)
            (i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ))
            (((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (b₁.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
              ((Z.comparisons i).mixedDM b₁)
              (stackFiniteLocallyFree_pullback
                ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
              (i + (b₁.pair.dimension : ℤ) - (r : ℤ))) (x.val b₁))) := by
      rw [EdidinGrahamChowComparisons.fstPullback_def]
      exact rationalChowFlatPullback_reindex _ _ _ _ _ _ _ _
    have stepR : (Z.comparisons (i - (j : ℤ))).sndPullback
          ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
          ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩
          ((rationalChowReindex
              (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) by omega))
            (((Classical.choose (equivariantChernOperations_compatible (K := k)))
              (b₂.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
              ((Z.comparisons i).mixedDM b₂)
              (stackFiniteLocallyFree_pullback
                ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
              (i + (b₂.pair.dimension : ℤ) - (r : ℤ))) (x.val b₂))) =
        rationalChowReindex
          (show i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) +
              (b₁.pair.dimension : ℤ) =
            i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) +
              (b₂.pair.dimension : ℤ) by ring)
          (rationalChowReindex
            (congrArg (· + (b₁.pair.dimension : ℤ))
              (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) by omega))
            (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
              ((Z.comparisons i).mixedDM b₂)
              (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
              ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
              ((Z.comparisons i).sndDim b₁ b₂)
              (i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ))
              (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                (b₂.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                ((Z.comparisons i).mixedDM b₂)
                (stackFiniteLocallyFree_pullback
                  ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
                (i + (b₂.pair.dimension : ℤ) - (r : ℤ))) (x.val b₂)))) := by
      rw [EdidinGrahamChowComparisons.sndPullback_def]
      simp only [LinearMap.comp_apply]
      exact congrArg _ (rationalChowFlatPullback_reindex _ _ _ _ _ _ _ _)
    simp only [LinearMap.comp_apply]
    refine Eq.trans stepL ?_
    refine Eq.trans (congrArg (fun w => rationalChowReindex
              (congrArg (· + (b₂.pair.dimension : ℤ))
                (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                  i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega)) w) h3₁'.symm) ?_
    refine Eq.trans (show rationalChowReindex
            (congrArg (· + (b₂.pair.dimension : ℤ))
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
            (rationalChowReindex
              (show (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)) -
                    (j : ℤ) =
                  i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) +
                    (b₂.pair.dimension : ℤ) by omega)
              (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                ((Z.comparisons i).comparisonDM b₁ b₂)
                (stackFiniteLocallyFree_pullback
                  ((b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
                  (stackFiniteLocallyFree_pullback
                    ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j
                (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)))
                (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
                  ((Z.comparisons i).mixedDM b₁)
                  (b₁.commonFst b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                  ((Z.comparisons i).fstFlat b₁ b₂) b₂.pair.dimension
                  ((Z.comparisons i).fstDim b₁ b₂)
                  (i + (b₁.pair.dimension : ℤ) - (r : ℤ)) (x.val b₁)))) = rationalChowReindex
            (congrArg (· + (b₂.pair.dimension : ℤ))
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
            (rationalChowReindex
              (show (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)) -
                    (j : ℤ) =
                  i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) +
                    (b₂.pair.dimension : ℤ) by omega)
              (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                ((Z.comparisons i).comparisonDM b₁ b₂)
                (stackFiniteLocallyFree_pullback
                  ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
                  (stackFiniteLocallyFree_pullback
                    ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j
                (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)))
                (rationalChowReindex
                  (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ) =
                    i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ) by ring)
                  (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
                    ((Z.comparisons i).mixedDM b₂)
                    (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                    ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
                    ((Z.comparisons i).sndDim b₁ b₂)
                    (i + (b₂.pair.dimension : ℤ) - (r : ℤ)) (x.val b₂))))) from by
            congr 1
            congr 1
            rw [hcompat_i', hisoW (i + (b₁.pair.dimension : ℤ) - (r : ℤ) +
              (b₂.pair.dimension : ℤ))]) ?_
    refine Eq.trans (show rationalChowReindex
            (congrArg (· + (b₂.pair.dimension : ℤ))
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
            (rationalChowReindex
              (show (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)) -
                    (j : ℤ) =
                  i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) +
                    (b₂.pair.dimension : ℤ) by omega)
              (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                ((Z.comparisons i).comparisonDM b₁ b₂)
                (stackFiniteLocallyFree_pullback
                  ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
                  (stackFiniteLocallyFree_pullback
                    ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j
                (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)))
                (rationalChowReindex
                  (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ) =
                    i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ) by ring)
                  (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
                    ((Z.comparisons i).mixedDM b₂)
                    (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                    ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
                    ((Z.comparisons i).sndDim b₁ b₂)
                    (i + (b₂.pair.dimension : ℤ) - (r : ℤ)) (x.val b₂))))) = rationalChowReindex
            (congrArg (· + (b₂.pair.dimension : ℤ))
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
            (rationalChowReindex
              (show (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)) -
                    (j : ℤ) =
                  i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) +
                    (b₂.pair.dimension : ℤ) by omega)
              (rationalChowReindex
                (congrArg (· - (j : ℤ))
                  (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ) =
                    i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ) by ring))
                (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                  (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                  ((Z.comparisons i).comparisonDM b₁ b₂)
                  (stackFiniteLocallyFree_pullback
                    ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
                    (stackFiniteLocallyFree_pullback
                      ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j
                  (i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ)))
                  (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
                    ((Z.comparisons i).mixedDM b₂)
                    (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                    ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
                    ((Z.comparisons i).sndDim b₁ b₂)
                    (i + (b₂.pair.dimension : ℤ) - (r : ℤ)) (x.val b₂))))) from by
            rw [ordinaryChernFamily_reindex]) ?_
    refine Eq.trans (show rationalChowReindex
            (congrArg (· + (b₂.pair.dimension : ℤ))
              (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega))
            (rationalChowReindex
              (show (i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ)) -
                    (j : ℤ) =
                  i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) +
                    (b₂.pair.dimension : ℤ) by omega)
              (rationalChowReindex
                (congrArg (· - (j : ℤ))
                  (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ) =
                    i + (b₁.pair.dimension : ℤ) - (r : ℤ) + (b₂.pair.dimension : ℤ) by ring))
                (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                  (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                  ((Z.comparisons i).comparisonDM b₁ b₂)
                  (stackFiniteLocallyFree_pullback
                    ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
                    (stackFiniteLocallyFree_pullback
                      ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j
                  (i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ)))
                  (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
                    ((Z.comparisons i).mixedDM b₂)
                    (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                    ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
                    ((Z.comparisons i).sndDim b₁ b₂)
                    (i + (b₂.pair.dimension : ℤ) - (r : ℤ)) (x.val b₂))))) = rationalChowReindex
            (show i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) +
                (b₁.pair.dimension : ℤ) =
              i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) +
                (b₂.pair.dimension : ℤ) by ring)
            (rationalChowReindex
              (congrArg (· + (b₁.pair.dimension : ℤ))
                (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                  i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) by omega))
              (rationalChowReindex
                (show (i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ)) -
                      (j : ℤ) =
                    i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) +
                      (b₁.pair.dimension : ℤ) by omega)
                (((Classical.choose (equivariantChernOperations_compatible (K := k)))
                  (b₁.common b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                  ((Z.comparisons i).comparisonDM b₁ b₂)
                  (stackFiniteLocallyFree_pullback
                    ((b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left)
                    (stackFiniteLocallyFree_pullback
                      ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F)) j
                  (i + (b₂.pair.dimension : ℤ) - (r : ℤ) + (b₁.pair.dimension : ℤ)))
                  (rationalChowFlatPullback ((Z.comparisons i).comparisonDM b₁ b₂)
                    ((Z.comparisons i).mixedDM b₂)
                    (b₁.commonSnd b₂ (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
                    ((Z.comparisons i).sndFlat b₁ b₂) b₁.pair.dimension
                    ((Z.comparisons i).sndDim b₁ b₂)
                    (i + (b₂.pair.dimension : ℤ) - (r : ℤ)) (x.val b₂))))) from by
            simp only [rationalChowReindex_trans_apply]) ?_
    refine Eq.trans (congrArg (fun w => rationalChowReindex
                (show i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) +
                    (b₁.pair.dimension : ℤ) =
                  i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) +
                    (b₂.pair.dimension : ℤ) by ring) w)
              (congrArg (fun w => rationalChowReindex
                (congrArg (· + (b₁.pair.dimension : ℤ))
                  (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
                    i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) by omega)) w) h3₂')) ?_
    exact stepR.symm
  simp only [stageChern_apply]
  exact stage_eq_of_common (t₁ := (equivariantChowEval Z i hZ b₁).toLinearMap)
    (t₂ := (equivariantChowEval Z i hZ b₂).toLinearMap)
    (s₁ := equivariantChowEval Z (i - (j : ℤ)) hZ
      ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩)
    (s₂ := equivariantChowEval Z (i - (j : ℤ)) hZ
      ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩)
    (a₁ := (rationalChowReindex
        (show i + (b₁.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
          i - (j : ℤ) + (b₁.pair.dimension : ℤ) - (r : ℤ) by omega)).comp
      ((Classical.choose (equivariantChernOperations_compatible (K := k)))
        (b₁.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
        ((Z.comparisons i).mixedDM b₁)
        (stackFiniteLocallyFree_pullback
          ((b₁.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
        (i + (b₁.pair.dimension : ℤ) - (r : ℤ))))
    (a₂ := (rationalChowReindex
        (show i + (b₂.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
          i - (j : ℤ) + (b₂.pair.dimension : ℤ) - (r : ℤ) by omega)).comp
      ((Classical.choose (equivariantChernOperations_compatible (K := k)))
        (b₂.mixed (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action))
        ((Z.comparisons i).mixedDM b₂)
        (stackFiniteLocallyFree_pullback
          ((b₂.toQuotient (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Z.stack Z.action)).left) F) j
        (i + (b₂.pair.dimension : ℤ) - (r : ℤ))))
    (f₁' := (Z.comparisons (i - (j : ℤ))).fstPullback
      ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
      ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩)
    (f₂' := (Z.comparisons (i - (j : ℤ))).sndPullback
      ⟨b₁.codim, hb₁, b₁.pair, b₁.classifying, b₁.classifies⟩
      ⟨b₂.codim, hb₂, b₂.pair, b₂.classifying, b₂.classifies⟩)
    hfbi.injective hcompat' hcommon x

end HodgeAtoms.Stack
