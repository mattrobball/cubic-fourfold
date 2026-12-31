module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.classifyingSmooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.commonMixedMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackExists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.LinearAlgebra.LinearEquiv.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The projection of the mixed space of a good pair to the quotient is representable and smooth. -/
private theorem toQuotient_isRepresentableWith_smooth {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver (Tgrp).X (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v d) :
    IsRepresentableWith (HoldsViaSome @Smooth) (a.toQuotient q).left :=
  isRepresentableWith_fst_of_isTwoCartesian
    (stackTwoFibreProductCartesianCell_isTwoCartesian q.left a.classifying.left)
    a.classifying_isRepresentableWith_smooth

/-- Two normal cone embeddings of the mixed maps at two good pairs, induced by the same conormal
surjection, give the same operation `A_v^T(X) ⟶ A_{v-s}^T(F)`. -/
@[blueprint "moving_pullback_at_mixed_pair_pair_indep"]
theorem movingPullbackAtMixedPair_pair_indep {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (hf : IsClosedImmersion (equivariantQuotientMap F X i))
    (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a a' : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (stable' : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a'.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (G' : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a'.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a' stable')) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a' stable').toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (cell_a : (show ((shiftedStablePair s a stable).mixed
          (stackActionQuotientForget Tgrp F.stack F.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor from
        ((shiftedStablePair s a stable).toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left) ≫
      (show (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor from
        equivariantQuotientMap F X i) ≅
      (show ((shiftedStablePair s a stable).mixed
          (stackActionQuotientForget Tgrp F.stack F.action)).X.toSchPseudofunctor ⟶
        (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor from
        (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack
          X.action i).left) ≫
      (show (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor from
        (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left))
    (ha : (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (equivariantQuotientMap F X i)
      (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
      ((shiftedStablePair s a stable).toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack
        X.action i).left cell_a).app ⟨b⟩).toFunctor.IsEquivalence))
    (hGind : G.IsInducedBy (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
      cell_a q)
    (cell_a' : (show ((shiftedStablePair s a' stable').mixed
          (stackActionQuotientForget Tgrp F.stack F.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor from
        ((shiftedStablePair s a' stable').toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left) ≫
      (show (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor from
        equivariantQuotientMap F X i) ≅
      (show ((shiftedStablePair s a' stable').mixed
          (stackActionQuotientForget Tgrp F.stack F.action)).X.toSchPseudofunctor ⟶
        (a'.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor from
        (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a'.classifying X.stack
          X.action i).left) ≫
      (show (a'.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor from
        (a'.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left))
    (ha' : (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (equivariantQuotientMap F X i)
      (a'.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
      ((shiftedStablePair s a' stable').toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a'.classifying X.stack
        X.action i).left cell_a').app ⟨b⟩).toFunctor.IsEquivalence))
    (hG'ind : G'.IsInducedBy (a'.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
      cell_a' q) :
    movingPullbackAtMixedPair F X i N s v hX hF a stable G =
      movingPullbackAtMixedPair F X i N s v hX hF a' stable' G' := by
  let qF := stackActionQuotientForget Tgrp F.stack F.action
  let qX := stackActionQuotientForget Tgrp X.stack X.action
  obtain ⟨w_c, sF, sF', cF, cX, hsF, hsF', hcoh⟩ := exists_commonMixedMap
    ((shiftedStablePair s a stable).toQuotient qF)
    ((shiftedStablePair s a' stable').toQuotient qF)
    (a.toQuotient qX) (a'.toQuotient qX) (equivariantQuotientMap F X i)
    (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
    (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a'.classifying X.stack X.action i)
    cell_a cell_a' ha ha'
  have hpZ := toQuotient_isRepresentableWith_smooth qX a
  have hpZ' := toQuotient_isRepresentableWith_smooth qX a'
  have hpF : IsRepresentableWith (HoldsViaSome @Smooth) (a.commonFst a' qX).left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian (a.toQuotient qX).left
        (a'.toQuotient qX).left) hpZ'
  have hpS : IsRepresentableWith (HoldsViaSome @Smooth) (a.commonSnd a' qX).left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
        (a.toQuotient qX).left (a'.toQuotient qX).left)) hpZ
  let cell₁ := α_ ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
        qF).left ((shiftedStablePair s a stable).toQuotient qF).left
      (equivariantQuotientMap F X i) ≪≫
    Bicategory.whiskerLeftIso ((shiftedStablePair s a stable).commonFst
      (shiftedStablePair s a' stable') qF).left cell_a ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso sF (a.toQuotient qX).left ≪≫ α_ _ _ _
  obtain ⟨Gc, hGcInd⟩ := exists_isInducedBy_of_smooth_base_change
    (hW₁ := (F.comparisons (v - (s : ℤ))).comparisonDM (shiftedStablePair s a stable)
      (shiftedStablePair s a' stable'))
    ha hpZ hN q G (a.commonFst a' qX)
    ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable') qF)
    sF hsF hpF ((X.comparisons v).mixedDM a) ((X.comparisons v).comparisonDM a a')
    (pW₁ := ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
      qF).left.vcomp ((shiftedStablePair s a stable).toQuotient qF).left)
    (pZ₁ := (a.commonFst a' qX).left.vcomp (a.toQuotient qX).left)
    (cell₁ := cell₁) (Iso.refl _) (Iso.refl _)
  have hgcF := fun k₀ z => normalConeBundleVirtualPullback_flatPullback_of_isInducedBy
    (hW₁ := (F.comparisons (v - (s : ℤ))).comparisonDM (shiftedStablePair s a stable)
      (shiftedStablePair s a' stable'))
    ha hf hpZ G hGind (a.commonFst a' qX)
    ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable') qF)
    sF hsF hpF ((X.comparisons v).comparisonDM a a')
    (pW₁ := ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
      qF).left.vcomp ((shiftedStablePair s a stable).toQuotient qF).left)
    (pZ₁ := (a.commonFst a' qX).left.vcomp (a.toQuotient qX).left)
    (cell₁ := cell₁) (Iso.refl _) (Iso.refl _)
    (by
      erw [Bicategory.id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id,
        Category.comp_id]
      rfl)
    Gc hGcInd ((X.comparisons v).mixedDM a) a'.pair.dimension
    ((X.comparisons v).fstFlat a a') ((X.comparisons v).fstDim a a')
    ((F.comparisons (v - (s : ℤ))).fstFlat _ _) ((F.comparisons (v - (s : ℤ))).fstDim _ _) k₀ z
  have hgcS := fun k₀ z => normalConeBundleVirtualPullback_flatPullback_of_isInducedBy
    (hW₁ := (F.comparisons (v - (s : ℤ))).comparisonDM (shiftedStablePair s a stable)
      (shiftedStablePair s a' stable'))
    ha' hf hpZ' G' hG'ind (a.commonSnd a' qX)
    ((shiftedStablePair s a stable).commonSnd (shiftedStablePair s a' stable') qF)
    sF' hsF' hpS ((X.comparisons v).comparisonDM a a')
    (pW₁ := ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
      qF).left.vcomp ((shiftedStablePair s a stable).toQuotient qF).left)
    (pZ₁ := (a.commonFst a' qX).left.vcomp (a.toQuotient qX).left)
    (cell₁ := cell₁) cF cX
    hcoh
    Gc hGcInd ((X.comparisons v).mixedDM a') a.pair.dimension
    ((X.comparisons v).sndFlat a a') ((X.comparisons v).sndDim a a')
    ((F.comparisons (v - (s : ℤ))).sndFlat _ _) ((F.comparisons (v - (s : ℤ))).sndDim _ _) k₀ z
  have hgysCast : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂)
      {W₀ Z₀ : StackOver (Spec (CommRingCat.of k))} {w₀ : StackOver.Hom W₀ Z₀}
      {hW₀ : IsSeparatedDMFiniteType W₀} {hZ₀ : IsSeparatedDMFiniteType Z₀} {s₀ : ℕ}
      {E₀ : StackFiniteLocallyFreeModule W₀.X}
      (H : NormalConeEmbeddingInBundle w₀ hW₀ s₀ E₀) (x : rationalChowGroup Z₀.X k₁),
      normalConeBundleVirtualPullback H hZ₀ k₂ (rationalChowReindex h x) =
        rationalChowReindex (show k₁ - (s₀ : ℤ) = k₂ - (s₀ : ℤ) by rw [h])
          (normalConeBundleVirtualPullback H hZ₀ k₁ x) := by
    intro k₁ k₂ h W₀ Z₀ w₀ hW₀ hZ₀ s₀ E₀ H x
    subst h
    simp [rationalChowReindex, LinearEquiv.cast_refl_apply]
  have hflatCast : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂)
      {Y₀ Y₁ : StackOver (Spec (CommRingCat.of k))}
      (hY₁ : IsDeligneMumford Y₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y₁ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y₁)
      (hY₀ : IsDeligneMumford Y₀.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y₀ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y₀)
      (φ : StackOver.Hom Y₁ Y₀) (hφ : IsFlatMorphismDMStacks φ.left) (m : ℕ)
      (hm : IsPureRelativeDimensionDMStacks φ.left m) (x : rationalChowGroup Y₀.X k₁),
      rationalChowFlatPullback hY₁ hY₀ φ hφ m hm k₂ (rationalChowReindex h x) =
        rationalChowReindex (show k₁ + (m : ℤ) = k₂ + (m : ℤ) by rw [h])
          (rationalChowFlatPullback hY₁ hY₀ φ hφ m hm k₁ x) := by
    intro k₁ k₂ h Y₀ Y₁ hY₁ hY₀ φ hφ m hm x
    subst h
    simp [rationalChowReindex, LinearEquiv.cast_refl_apply]
  apply LinearMap.ext
  intro x
  have hcompatX : (X.comparisons v).fstPullback a a' (equivariantChowEval X v hX a x) =
      (X.comparisons v).sndPullback a a' (equivariantChowEval X v hX a' x) := by
    have hx : x.val ∈ edidinGrahamEquivariantChowGroup (X.comparisons v) := by
      rw [← equivariantChowGroup_eq_of_nonempty X v hX]
      exact x.property
    exact hx a a'
  have hcompatF : (F.comparisons (v - (s : ℤ))).fstPullback (shiftedStablePair s a stable)
        (shiftedStablePair s a' stable')
        (equivariantChowEval F (v - (s : ℤ)) hF (shiftedStablePair s a stable)
          (movingPullbackAtMixedPair F X i N s v hX hF a' stable' G' x)) =
      (F.comparisons (v - (s : ℤ))).sndPullback (shiftedStablePair s a stable)
        (shiftedStablePair s a' stable')
        (equivariantChowEval F (v - (s : ℤ)) hF (shiftedStablePair s a' stable')
          (movingPullbackAtMixedPair F X i N s v hX hF a' stable' G' x)) := by
    have hy : (movingPullbackAtMixedPair F X i N s v hX hF a' stable' G' x).val ∈
        edidinGrahamEquivariantChowGroup (F.comparisons (v - (s : ℤ))) := by
      rw [← equivariantChowGroup_eq_of_nonempty F (v - (s : ℤ)) hF]
      exact (movingPullbackAtMixedPair F X i N s v hX hF a' stable' G' x).property
    exact hy _ _
  have hfstBij : Function.Bijective ((F.comparisons (v - (s : ℤ))).fstPullback
      (shiftedStablePair s a stable) (shiftedStablePair s a' stable')) :=
    ((equivariantChow_stableEvaluation r F.stack F.action F.isDM
      (v - (s : ℤ))).choose_spec hF).1 _ _
  apply ((equivariantChowEval F (v - (s : ℤ)) hF (shiftedStablePair s a stable)).bijective.injective)
  apply hfstBij.injective
  rw [hcompatF, movingPullbackAtMixedPair_eval_apply i N s v hX hF a stable G x,
    movingPullbackAtMixedPair_eval_apply i N s v hX hF a' stable' G' x]
  have eF : (F.comparisons (v - (s : ℤ))).fstPullback (shiftedStablePair s a stable)
        (shiftedStablePair s a' stable')
        (rationalChowReindex
          (show v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
            v - (s : ℤ) + a.pair.dimension - (r : ℤ) by ring)
          (normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
            (v + a.pair.dimension - r) (equivariantChowEval X v hX a x))) =
      rationalChowReindex
        (show ((v + a.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ))) - (s : ℤ) =
          (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
          show (v + a.pair.dimension - (r : ℤ) + a'.pair.dimension) - (s : ℤ) =
            (v - (s : ℤ)) + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
        (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
          (v + a.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ))
          (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
            ((X.comparisons v).mixedDM a)
            (a.commonFst a' (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons v).fstFlat a a') (a'.pair.dimension)
            ((X.comparisons v).fstDim a a')
            (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x))) := by
    rw [show (F.comparisons (v - (s : ℤ))).fstPullback (shiftedStablePair s a stable)
          (shiftedStablePair s a' stable') =
        rationalChowFlatPullback ((F.comparisons (v - (s : ℤ))).comparisonDM _ _)
          ((F.comparisons (v - (s : ℤ))).mixedDM _)
          ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
            (stackActionQuotientForget Tgrp F.stack F.action))
          ((F.comparisons (v - (s : ℤ))).fstFlat _ _) _
          ((F.comparisons (v - (s : ℤ))).fstDim _ _) _ from rfl]
    calc rationalChowFlatPullback ((F.comparisons (v - (s : ℤ))).comparisonDM _ _)
          ((F.comparisons (v - (s : ℤ))).mixedDM _)
          ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
            (stackActionQuotientForget Tgrp F.stack F.action))
          ((F.comparisons (v - (s : ℤ))).fstFlat _ _) _
          ((F.comparisons (v - (s : ℤ))).fstDim _ _) _
          (rationalChowReindex (show v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
              v - (s : ℤ) + a.pair.dimension - (r : ℤ) by ring)
            (normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
              (v + a.pair.dimension - r) (equivariantChowEval X v hX a x)))
        = rationalChowReindex (show (v + a.pair.dimension - (r : ℤ) - (s : ℤ)) +
              ((shiftedStablePair s a' stable').pair.dimension : ℤ) =
            (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
              ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
            show (v + a.pair.dimension - (r : ℤ) - (s : ℤ)) + a'.pair.dimension =
              (v - (s : ℤ)) + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
          (rationalChowFlatPullback ((F.comparisons (v - (s : ℤ))).comparisonDM _ _)
            ((F.comparisons (v - (s : ℤ))).mixedDM _)
            ((shiftedStablePair s a stable).commonFst (shiftedStablePair s a' stable')
              (stackActionQuotientForget Tgrp F.stack F.action))
            ((F.comparisons (v - (s : ℤ))).fstFlat _ _) _
            ((F.comparisons (v - (s : ℤ))).fstDim _ _) _
            (normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
              (v + a.pair.dimension - r) (equivariantChowEval X v hX a x))) :=
        hflatCast (show v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
          v - (s : ℤ) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) by
          show v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
            v - (s : ℤ) + a.pair.dimension - (r : ℤ); ring) _ _ _ _ _ _ _
      _ = rationalChowReindex
            (show ((v + a.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ))) - (s : ℤ) =
              (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
              show (v + a.pair.dimension - (r : ℤ) + a'.pair.dimension) - (s : ℤ) =
                (v - (s : ℤ)) + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
            (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
              (v + a.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ))
              (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
                ((X.comparisons v).mixedDM a)
                (a.commonFst a' (stackActionQuotientForget Tgrp X.stack X.action))
                ((X.comparisons v).fstFlat a a') (a'.pair.dimension)
                ((X.comparisons v).fstDim a a')
                (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x))) := by
          change _ = rationalChowReindex _
            (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
              (v + a.pair.dimension - (r : ℤ) + (a'.pair.dimension : ℤ))
              (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
                ((X.comparisons v).mixedDM a)
                (a.commonFst a' (stackActionQuotientForget Tgrp X.stack X.action))
                ((X.comparisons v).fstFlat a a') (a'.pair.dimension)
                ((X.comparisons v).fstDim a a')
                (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x)))
          refine Eq.trans ?_ (congrArg (rationalChowReindex _)
            (hgcF (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x)))
          simp only [rationalChowReindex]
          exact (LinearEquiv.cast_cast (R := ℚ) (M := rationalChowGroup _) _ _ _).symm
  have eS : (F.comparisons (v - (s : ℤ))).sndPullback (shiftedStablePair s a stable)
        (shiftedStablePair s a' stable')
        (rationalChowReindex
          (show v + a'.pair.dimension - (r : ℤ) - (s : ℤ) =
            v - (s : ℤ) + a'.pair.dimension - (r : ℤ) by ring)
          (normalConeBundleVirtualPullback G' ((X.comparisons v).mixedDM a')
            (v + a'.pair.dimension - r) (equivariantChowEval X v hX a' x))) =
      rationalChowReindex
        (show (v + a'.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a stable).pair.dimension : ℤ)) - (s : ℤ) =
          (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
          show (v + a'.pair.dimension - (r : ℤ) + a.pair.dimension) - (s : ℤ) =
            (v - (s : ℤ)) + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
        (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
          (v + a'.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a stable).pair.dimension : ℤ))
          (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
            ((X.comparisons v).mixedDM a')
            (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons v).sndFlat a a') (a.pair.dimension)
            ((X.comparisons v).sndDim a a')
            (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x))) := by
    rw [show (F.comparisons (v - (s : ℤ))).sndPullback (shiftedStablePair s a stable)
          (shiftedStablePair s a' stable') =
        (rationalChowReindex (show (v - (s : ℤ)) +
              (shiftedStablePair s a' stable').pair.dimension - (r : ℤ) +
              (shiftedStablePair s a stable).pair.dimension =
            (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
              (shiftedStablePair s a' stable').pair.dimension by ring)).comp
          (rationalChowFlatPullback ((F.comparisons (v - (s : ℤ))).comparisonDM _ _)
            ((F.comparisons (v - (s : ℤ))).mixedDM _)
            ((shiftedStablePair s a stable).commonSnd (shiftedStablePair s a' stable')
              (stackActionQuotientForget Tgrp F.stack F.action))
            ((F.comparisons (v - (s : ℤ))).sndFlat _ _)
            (shiftedStablePair s a stable).pair.dimension
            ((F.comparisons (v - (s : ℤ))).sndDim _ _) _) from rfl]
    calc (rationalChowReindex (show (v - (s : ℤ)) +
              (shiftedStablePair s a' stable').pair.dimension - (r : ℤ) +
              (shiftedStablePair s a stable).pair.dimension =
            (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
              (shiftedStablePair s a' stable').pair.dimension by ring)
          (rationalChowFlatPullback ((F.comparisons (v - (s : ℤ))).comparisonDM _ _)
            ((F.comparisons (v - (s : ℤ))).mixedDM _)
            ((shiftedStablePair s a stable).commonSnd (shiftedStablePair s a' stable')
              (stackActionQuotientForget Tgrp F.stack F.action))
            ((F.comparisons (v - (s : ℤ))).sndFlat _ _)
            (shiftedStablePair s a stable).pair.dimension
            ((F.comparisons (v - (s : ℤ))).sndDim _ _) _
            (rationalChowReindex (show v + a'.pair.dimension - (r : ℤ) - (s : ℤ) =
                v - (s : ℤ) + a'.pair.dimension - (r : ℤ) by ring)
              (normalConeBundleVirtualPullback G' ((X.comparisons v).mixedDM a')
                (v + a'.pair.dimension - r) (equivariantChowEval X v hX a' x)))))
        = rationalChowReindex (show (v + a'.pair.dimension - (r : ℤ) - (s : ℤ) +
              ((shiftedStablePair s a stable).pair.dimension : ℤ)) =
            (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
              ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
            show (v + a'.pair.dimension - (r : ℤ) - (s : ℤ) + a.pair.dimension) =
              (v - (s : ℤ)) + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
          (rationalChowFlatPullback ((F.comparisons (v - (s : ℤ))).comparisonDM _ _)
            ((F.comparisons (v - (s : ℤ))).mixedDM _)
            ((shiftedStablePair s a stable).commonSnd (shiftedStablePair s a' stable')
              (stackActionQuotientForget Tgrp F.stack F.action))
            ((F.comparisons (v - (s : ℤ))).sndFlat _ _)
            (shiftedStablePair s a stable).pair.dimension
            ((F.comparisons (v - (s : ℤ))).sndDim _ _) _
            (normalConeBundleVirtualPullback G' ((X.comparisons v).mixedDM a')
              (v + a'.pair.dimension - r) (equivariantChowEval X v hX a' x))) := by
          exact (congrArg _ (hflatCast (show v + a'.pair.dimension - (r : ℤ) - (s : ℤ) =
            v - (s : ℤ) + (shiftedStablePair s a' stable').pair.dimension - (r : ℤ) by
            show v + a'.pair.dimension - (r : ℤ) - (s : ℤ) =
              v - (s : ℤ) + a'.pair.dimension - (r : ℤ); ring) _ _ _ _ _ _ _)).trans
            (by
              simp only [rationalChowReindex]
              exact LinearEquiv.cast_cast (R := ℚ) (M := rationalChowGroup _) _ _ _)
      _ = rationalChowReindex
            (show (v + a'.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a stable).pair.dimension : ℤ)) - (s : ℤ) =
              (v - (s : ℤ)) + (shiftedStablePair s a stable).pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
              show (v + a'.pair.dimension - (r : ℤ) + a.pair.dimension) - (s : ℤ) =
                (v - (s : ℤ)) + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
            (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
              (v + a'.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a stable).pair.dimension : ℤ))
              (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
                ((X.comparisons v).mixedDM a')
                (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
                ((X.comparisons v).sndFlat a a') (a.pair.dimension)
                ((X.comparisons v).sndDim a a')
                (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x))) := by
          change _ = rationalChowReindex _
            (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
              (v + a'.pair.dimension - (r : ℤ) + (a.pair.dimension : ℤ))
              (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
                ((X.comparisons v).mixedDM a')
                (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
                ((X.comparisons v).sndFlat a a') (a.pair.dimension)
                ((X.comparisons v).sndDim a a')
                (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x)))
          refine Eq.trans ?_ (congrArg (rationalChowReindex _)
            (hgcS (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x)))
          simp only [rationalChowReindex]
          exact (LinearEquiv.cast_cast (R := ℚ) (M := rationalChowGroup _) _ _ _).symm
  refine eF.trans (Eq.trans ?_ eS.symm)
  have hmid : normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
        (v + a.pair.dimension - (r : ℤ) +
          ((shiftedStablePair s a' stable').pair.dimension : ℤ))
        (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
          ((X.comparisons v).mixedDM a)
          (a.commonFst a' (stackActionQuotientForget Tgrp X.stack X.action))
          ((X.comparisons v).fstFlat a a') (a'.pair.dimension)
          ((X.comparisons v).fstDim a a')
          (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x)) =
      rationalChowReindex
        (show (v + a'.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a stable).pair.dimension : ℤ)) - (s : ℤ) =
          (v + a.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ)) - (s : ℤ) by
          show (v + a'.pair.dimension - (r : ℤ) + a.pair.dimension) - (s : ℤ) =
            (v + a.pair.dimension - (r : ℤ) + a'.pair.dimension) - (s : ℤ); ring)
        (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
          (v + a'.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a stable).pair.dimension : ℤ))
          (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
            ((X.comparisons v).mixedDM a')
            (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons v).sndFlat a a') (a.pair.dimension)
            ((X.comparisons v).sndDim a a')
            (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x))) := by
    calc normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
          (v + a.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ))
          (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
            ((X.comparisons v).mixedDM a)
            (a.commonFst a' (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons v).fstFlat a a') (a'.pair.dimension)
            ((X.comparisons v).fstDim a a')
            (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x))
        = normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
          (v + a.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ))
          (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
            ((X.comparisons v).mixedDM a)
            (a.commonFst a' (stackActionQuotientForget Tgrp X.stack X.action))
            ((X.comparisons v).fstFlat a a') (a'.pair.dimension)
            ((X.comparisons v).fstDim a a')
            (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x)) := by
          rfl
      _ = normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
          (v + a.pair.dimension - (r : ℤ) +
            ((shiftedStablePair s a' stable').pair.dimension : ℤ))
          (rationalChowReindex
            (show (v + a'.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a stable).pair.dimension : ℤ)) =
              (v + a.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ)) by
              show v + a'.pair.dimension - (r : ℤ) + a.pair.dimension =
                v + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring)
            (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
              ((X.comparisons v).mixedDM a')
              (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
              ((X.comparisons v).sndFlat a a') (a.pair.dimension)
              ((X.comparisons v).sndDim a a')
              (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x))) := by
          congr 1 <;> exact hcompatX.symm
      _ = rationalChowReindex
            (show (v + a'.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a stable).pair.dimension : ℤ)) - (s : ℤ) =
              (v + a.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ)) - (s : ℤ) by
              show (v + a'.pair.dimension - (r : ℤ) + a.pair.dimension) - (s : ℤ) =
                (v + a.pair.dimension - (r : ℤ) + a'.pair.dimension) - (s : ℤ); ring)
            (normalConeBundleVirtualPullback Gc ((X.comparisons v).comparisonDM a a')
              (v + a'.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a stable).pair.dimension : ℤ))
              (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
                ((X.comparisons v).mixedDM a')
                (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
                ((X.comparisons v).sndFlat a a') (a.pair.dimension)
                ((X.comparisons v).sndDim a a')
                (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x))) :=
          hgysCast (hZ₀ := (X.comparisons v).comparisonDM a a')
            (show v + a'.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a stable).pair.dimension : ℤ) =
              v + a.pair.dimension - (r : ℤ) +
                ((shiftedStablePair s a' stable').pair.dimension : ℤ) by
              show v + a'.pair.dimension - (r : ℤ) + a.pair.dimension =
                v + a.pair.dimension - (r : ℤ) + a'.pair.dimension; ring) Gc
            (rationalChowFlatPullback ((X.comparisons v).comparisonDM a a')
              ((X.comparisons v).mixedDM a')
              (a.commonSnd a' (stackActionQuotientForget Tgrp X.stack X.action))
              ((X.comparisons v).sndFlat a a') (a.pair.dimension)
              ((X.comparisons v).sndDim a a')
              (v + a'.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a' x))
  refine (congrArg (rationalChowReindex _) hmid).trans ?_
  simp only [rationalChowReindex]
  exact LinearEquiv.cast_cast (R := ℚ) (M := rationalChowGroup _) _ _ _

end HodgeAtoms.Stack
