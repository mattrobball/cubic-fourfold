module

public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
import all HodgeAtoms.Nodes.«def».chow.deformation_specialization
import all HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the deformation specialization of `x` vanishes, then `normalConeBundleVirtualPullback`
vanishes on `x`. -/
theorem normalConeBundleVirtualPullback_eq_zero_of_spec_eq_zero
    {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ)
    (x : rationalChowGroup Z.X a)
    (hSpec : (stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
      G.parameterFlat G.openFlat G.openDim a).exists.choose x = 0) :
    normalConeBundleVirtualPullback G hZ a x = 0 := by
  change rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat G.bundleDim
      (a - (r : ℤ))
    (rationalChowReindex (Int.sub_add_cancel a (r : ℤ)).symm
      (chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
        ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
          G.parameterFlat G.openFlat G.openDim a).exists.choose x))) = 0
  rw [hSpec]
  exact map_zero (rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat
      G.bundleDim (a - (r : ℤ))
    ∘ₗ rationalChowReindex (X := (bundleTotalSpace hW.1 G.bundle).X)
      (Int.sub_add_cancel a (r : ℤ)).symm
    ∘ₗ chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper)


/-- If `G.embed_* (sp_{W/Z}(x)) = y`, then `normalConeBundleVirtualPullback G hZ a x` equals
`rationalChowZeroSectionGysin` applied to (reindexed) `y`. -/
theorem normalConeBundleVirtualPullback_eq_of_embed_spec
    {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} {r : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (G : NormalConeEmbeddingInBundle w hW r E) (hZ : IsSeparatedDMFiniteType Z) (a : ℤ)
    (x : rationalChowGroup Z.X a)
    (y : rationalChowGroup (bundleTotalSpace hW.1 G.bundle).X a)
    (hEmbedSpec :
      chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
        ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
          G.parameterFlat G.openFlat G.openDim a).exists.choose x) = y) :
    normalConeBundleVirtualPullback G hZ a x =
      rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat G.bundleDim
        (a - (r : ℤ))
        (rationalChowReindex (Int.sub_add_cancel a (r : ℤ)).symm y) := by
  change rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat G.bundleDim
      (a - (r : ℤ))
    (rationalChowReindex (Int.sub_add_cancel a (r : ℤ)).symm
      (chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
        ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
          G.parameterFlat G.openFlat G.openDim a).exists.choose x))) = _
  rw [hEmbedSpec]

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A composite of four linear maps vanishes on `x` when the composite of the first two does. -/
private theorem linearMap_comp_apply_eq_zero {A B C D E : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
    [AddCommGroup E] [Module ℚ E] (f₁ : A →ₗ[ℚ] B) (f₂ : B →ₗ[ℚ] C) (f₃ : C →ₗ[ℚ] D)
    (f₄ : D →ₗ[ℚ] E) (x : A) (h : f₂ (f₁ x) = 0) : f₄.comp (f₃.comp (f₂.comp f₁)) x = 0 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, map_zero, map_zero]

/-- The pullback at a good pair vanishes on `x` when the virtual pullback along the mixed map
vanishes on the evaluation of `x`. -/
theorem movingPullbackAtMixedPair_eq_zero
    (F X : AffineEquivariantDMStack k r) (i : F.action.action ⟶ X.action.action)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (x : EquivariantChowGroup X v)
    (h : normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
      (v + a.pair.dimension - r) (equivariantChowEval X v hX a x) = 0) :
    movingPullbackAtMixedPair F X i N s v hX hF a stable G x = 0 := by
  exact linearMap_comp_apply_eq_zero _ _ _ _ x h

/-- The pullback at a good pair: evaluate, apply the virtual pullback along the mixed map, invert the
evaluation in the shifted degree. -/
theorem movingPullbackAtMixedPair_apply
    (F X : AffineEquivariantDMStack k r) (i : F.action.action ⟶ X.action.action)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (v : ℤ) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (stable : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (G : NormalConeEmbeddingInBundle
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a stable)) s
      (stackFiniteLocallyFree_pullback ((shiftedStablePair s a stable).toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N))
    (hdeg : v + a.pair.dimension - r - (s : ℤ) = v - (s : ℤ) + a.pair.dimension - r)
    (x : EquivariantChowGroup X v) :
    movingPullbackAtMixedPair F X i N s v hX hF a stable G x =
      (equivariantChowEval F (v - (s : ℤ)) hF (shiftedStablePair s a stable)).symm
        (rationalChowReindex (X := ((shiftedStablePair s a stable).mixed
            (stackActionQuotientForget Tgrp F.stack F.action)).X) hdeg
          (normalConeBundleVirtualPullback G ((X.comparisons v).mixedDM a)
            (v + a.pair.dimension - r) (equivariantChowEval X v hX a x))) := by
  exact rfl

/-- The pullback to the locus of rank `s` is the pullback along the inclusion of that locus followed
by `i`, for the restriction of `q`. -/
theorem conormalSurjectionRankPullback_eq
    {F X : AffineEquivariantDMStack k r} (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ) (v : ℤ) :
    conormalSurjectionRankPullback i hi q s v =
      conormalSurjectionPullback ((equivariantRankLocus F N s).inclusion ≫ i)
        (isClosedImmersion_coherentActionUnderlyingMap_comp (equivariantRankLocus F N s).inclusion i
          (equivariantRankLocus F N s).isClosed hi)
        ((equivariantRankLocus F N s).restriction hi q) s (equivariantRankLocus F N s).rank_eq v := by
  rfl

end HodgeAtoms.Stack
