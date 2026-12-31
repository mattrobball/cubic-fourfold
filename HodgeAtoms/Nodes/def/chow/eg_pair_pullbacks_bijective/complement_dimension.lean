module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.closed_chart
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.scheme_bound
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.total_atlas
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_mixed_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import Mathlib.AlgebraicGeometry.AffineSpace
import StacksFrontier.Topology.Dimension.Krull

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The count of dimensions in the stable range: if `dim W = k` is bounded by `dim U + (n - c)`
and `dim U + t ≤ d + r`, with `k = v + r - t + n` and `d - v < c ≤ n`, then `k < 0`. -/
private lemma stableRange_dimension_false {x y : WithBot ℕ∞} {v d : ℤ} {r t n c : ℕ} (hd : 0 ≤ d)
    (hx : x = WithBot.some (Int.toNat (v + r - t + n) : ℕ∞))
    (hxy : x ≤ y + (((n - c : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hy : y + ((t : ℕ∞) : WithBot ℕ∞) ≤ ((d.toNat : ℕ∞) : WithBot ℕ∞) + ((r : ℕ∞) : WithBot ℕ∞))
    (hc : c ≤ n) (hst : d - v < c) (hk : 0 ≤ v + r - t + n) : False := by
  have h1 : (((Int.toNat (v + r - t + n) : ℕ) : ℕ∞) : WithBot ℕ∞) + ((t : ℕ∞) : WithBot ℕ∞) ≤
      ((d.toNat : ℕ∞) : WithBot ℕ∞) + ((r : ℕ∞) : WithBot ℕ∞) +
        (((n - c : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    calc (((Int.toNat (v + r - t + n) : ℕ) : ℕ∞) : WithBot ℕ∞) + ((t : ℕ∞) : WithBot ℕ∞)
        = x + ((t : ℕ∞) : WithBot ℕ∞) := by rw [hx]
      _ ≤ y + (((n - c : ℕ) : ℕ∞) : WithBot ℕ∞) + ((t : ℕ∞) : WithBot ℕ∞) := add_le_add hxy le_rfl
      _ = y + ((t : ℕ∞) : WithBot ℕ∞) + (((n - c : ℕ) : ℕ∞) : WithBot ℕ∞) := add_right_comm _ _ _
      _ ≤ _ := add_le_add hy le_rfl
  have h2 : Int.toNat (v + r - t + n) + t ≤ d.toNat + r + (n - c) := by exact_mod_cast h1
  have h3 : ((n - c : ℕ) : ℤ) = (n : ℤ) - c := by omega
  omega

/-- The dimension estimate needs only the codimension of the second pair.
The comparison degree may be chosen independently of the pair indices. -/
theorem commonOpenBundle_complement_no_cycles_of_codim
    {K : Type u} [Field K] {t : ℕ} {v d v₀ d₀ : ℤ}
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t)))) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (hx : Nonempty (GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X))
    (hd : d = sSup {m : ℤ | ∃ x : GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X,
      HasDimensionAt (StackOver.ofSlice X.val X.property.1 X.property.2) x m})
    (a b : EdidinGrahamStablePair (K := K) t v₀ d₀) (hcod : d - v < b.codim)
    (hMa : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget _ X A))) :
    letI := a.pair.action
    letI := b.pair.action
    ∀ (ℱ : FiniteLocallyFreeSheaf a.pair.quotient.left)
    (covE : Limits.pullback a.pair.openTorsor.E.hom
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K)))).hom ⟶
      ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left)
    (Z_Ba : Set ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left)
    (ℳ : StackFiniteLocallyFreeModule (a.mixed (stackActionQuotientForget _ X A)).X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection
      (a.mixed (stackActionQuotientForget _ X A)).X hMa.1 b.pair.dimension ℳ)
    (toE_Ba : StackInGroupoids.Hom (bundleTotalSpace hMa.1 bundle).X
      (schemeStack ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left))
    (Z₀ : ClosedSubstack (bundleTotalSpace hMa.1 bundle).X)
    (hsq : IsPullback covE
      (Limits.pullback.fst a.pair.openTorsor.E.hom
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K)))).hom)
      ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom
      a.pair.openTorsor.π.left)
    (hZ_preimage : covE.base ⁻¹' Z_Ba =
      (Limits.pullback.snd a.pair.openTorsor.E.hom
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K)))).hom).base ⁻¹'
        (Set.range b.pair.openTorsor.eps.left)ᶜ)
    (htoE_comm : toE_Ba.vcomp (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom) =
      (bundleProj hMa.1 bundle).left.vcomp
        (StackOver.twoFibreProductSnd (stackActionQuotientForget _ X A) a.classifying).left)
    (hZ₀_sub : ∀ (T : Scheme.{u})
        (y : (bundleTotalSpace hMa.1 bundle).X.toSchPseudofunctor.obj ⟨op T⟩),
      Z₀.objects.prop ⟨op T⟩ y →
        Set.range ((toE_Ba.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_Ba)
    (hEb_equiv : ∀ c : Scheme.{u}ᵒᵖ,
      ((twoFibreProductLift.{u, u + 1}
        (StackOver.twoFibreProductSnd (stackActionQuotientForget _ X A) a.classifying).left
        (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom)
        (bundleProj hMa.1 bundle).left toE_Ba (eqToIso htoE_comm.symm)).app ⟨c⟩).toFunctor.IsEquivalence),
    let k : ℤ := v + a.pair.dimension - t + b.pair.dimension
    ∀ W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver (bundleTotalSpace hMa.1 bundle)),
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) → ¬ 0 ≤ k := by
  intro ℱ covE Z_Ba ℳ bundle toE_Ba Z₀ hsq hZ_preimage htoE_comm hZ₀_sub hEb_equiv k W hW_dim hk0
  let _ := a.pair.action
  let _ := b.pair.action
  let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))) X A
  let E_Ba := (MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
    ((totalSpaceScheme a.pair.quotient.left).obj ℱ)
  let V_b : Over (Spec (CommRingCat.of K)) :=
    Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
      (Spec (CommRingCat.of K)))
  -- An étale atlas `U'` of the mixed stack with `dim U' + t ≤ d + dim V_a`.
  have hatlas := eg_mixed_atlas_dim_bound t X A hX hx a hMa.1
  dsimp only at hatlas
  rw [← hd] at hatlas
  obtain ⟨hd0, U', p', hp'_et, hp'_surj, hdimU'⟩ := hatlas
  have hlft := IntegralSubstack.chart_locallyOfFiniteType (a.mixed q) hMa.2.2 U' p' hp'_et
  -- The atlas `U' ×_{B_a} E_Ba` of the total space, whose map to `E_Ba` is the projection.
  obtain ⟨f, e, he_et, he_surj, hpt⟩ := exists_atlas_over_total
    (M := (a.mixed q).X) (V := (bundleTotalSpace hMa.1 bundle).X)
    (StackOver.twoFibreProductSnd q a.classifying).left E_Ba.hom (bundleProj hMa.1 bundle).left
    toE_Ba (eqToIso htoE_comm.symm) hEb_equiv p' hp'_et hp'_surj
  have hW_le := integralClosedSubstack_dimension_le_of_range (bundleTotalSpace hMa.1 bundle) toE_Ba
    Z₀ Z_Ba hZ₀_sub e he_et he_surj W (pullback.snd f E_Ba.hom) hpt
  -- The closed locus `Z_Ba` has relative dimension at most `dim V_b - codim` over `B_a`.
  have hE_sm : Smooth E_Ba.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme ℱ
  have hE_lft : LocallyOfFiniteType E_Ba.hom := inferInstance
  have hV_lft : LocallyOfFiniteType V_b.hom := inferInstanceAs (LocallyOfFiniteType
    ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
      (Spec (CommRingCat.of K))))
  have hb_open : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  let _ := a.pair.openTorsor.act
  have htor := a.pair.openTorsor.isTorsor
  have hπ_flat : Flat a.pair.openTorsor.π.left := htor.isFlat
  have hπ_surj : Surjective a.pair.openTorsor.π.left := htor.isSurjective
  have hπ_lfp : LocallyOfFinitePresentation a.pair.openTorsor.π.left :=
    htor.locallyOfFinitePresentation
  obtain ⟨Z, j, hj, hrange, hempty, hrel⟩ := exists_closedSubscheme_relativeDimensionLE V_b
    b.pair.openTorsor.eps.left b.pair.codimension a.pair.openTorsor.π.left
    a.pair.openTorsor.E.hom E_Ba.hom covE hsq Z_Ba hZ_preimage
  have hj_lft : LocallyOfFiniteType (j ≫ E_Ba.hom) := inferInstance
  rw [← hrange] at hW_le
  by_cases hc : b.codim ≤ b.pair.dimension
  · exact stableRange_dimension_false hd0 hW_dim
      (hW_le.trans (krullDim_preimage_snd_le _ hlft f E_Ba.hom j (b.pair.dimension - b.codim)))
      hdimU' hc hcod hk0
  · have hZe : IsEmpty Z := hempty (not_le.mp hc)
    have he : IsEmpty ((pullback.snd f E_Ba.hom).base ⁻¹' Set.range j.base : Set _) :=
      ⟨fun x => hZe.false x.2.choose⟩
    rw [(Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mpr he, le_bot_iff, hW_dim] at hW_le
    exact WithBot.coe_ne_bot hW_le

/-- In the stable range `d - v < b.codim`, the closed complement `Z₀` in the associated
rank-`b.pair.dimension` vector bundle `E_b` over the mixed stack `a.mixed q` (where
`q = stackActionQuotientForget _ X A : [X/T] → BT`) carries no integral closed substacks of
dimension `k = v + a.pair.dimension - t + b.pair.dimension` (when `0 ≤ k`). Here
`a.pair.dimension` is `dim V_a` and `b.pair.dimension` is `dim V_b = r_b` for the good pairs
`(V_a, P_a, B_a)` and `(V_b, P_b, B_b)` inside the stable pairs `a` and `b`, `Z_Ba` is the closed
locus in the total space scheme `E_Ba` of `ℱ`, and the fibrewise equivalence hypothesis says the
induced functor on `T`-points is an equivalence for every scheme `T`. -/
@[blueprint "eg_pair_complement_dimension"]
theorem commonOpenBundle_complement_no_cycles
    {K : Type u} [Field K] {t : ℕ} {v d : ℤ}
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t)))) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (hx : Nonempty (GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X))
    (hd : d = sSup {m : ℤ | ∃ x : GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X,
      HasDimensionAt (StackOver.ofSlice X.val X.property.1 X.property.2) x m})
    (a b : EdidinGrahamStablePair (K := K) t v d)
    (hMa : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget _ X A))) :
    letI := a.pair.action
    letI := b.pair.action
    ∀ (ℱ : FiniteLocallyFreeSheaf a.pair.quotient.left)
    (covE : Limits.pullback a.pair.openTorsor.E.hom
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K)))).hom ⟶
      ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left)
    (Z_Ba : Set ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left)
    (ℳ : StackFiniteLocallyFreeModule (a.mixed (stackActionQuotientForget _ X A)).X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection
      (a.mixed (stackActionQuotientForget _ X A)).X hMa.1 b.pair.dimension ℳ)
    (toE_Ba : StackInGroupoids.Hom (bundleTotalSpace hMa.1 bundle).X
      (schemeStack ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left))
    (Z₀ : ClosedSubstack (bundleTotalSpace hMa.1 bundle).X)
    (hsq : IsPullback covE
      (Limits.pullback.fst a.pair.openTorsor.E.hom
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K)))).hom)
      ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom
      a.pair.openTorsor.π.left)
    (hZ_preimage : covE.base ⁻¹' Z_Ba =
      (Limits.pullback.snd a.pair.openTorsor.E.hom
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          (Spec (CommRingCat.of K)))).hom).base ⁻¹'
        (Set.range b.pair.openTorsor.eps.left)ᶜ)
    (htoE_comm : toE_Ba.vcomp (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
        ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom) =
      (bundleProj hMa.1 bundle).left.vcomp
        (StackOver.twoFibreProductSnd (stackActionQuotientForget _ X A) a.classifying).left)
    (hZ₀_sub : ∀ (T : Scheme.{u})
        (y : (bundleTotalSpace hMa.1 bundle).X.toSchPseudofunctor.obj ⟨op T⟩),
      Z₀.objects.prop ⟨op T⟩ y →
        Set.range ((toE_Ba.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_Ba)
    (hEb_equiv : ∀ c : Scheme.{u}ᵒᵖ,
      ((twoFibreProductLift.{u, u + 1}
        (StackOver.twoFibreProductSnd (stackActionQuotientForget _ X A) a.classifying).left
        (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom)
        (bundleProj hMa.1 bundle).left toE_Ba (eqToIso htoE_comm.symm)).app ⟨c⟩).toFunctor.IsEquivalence),
    let k : ℤ := v + a.pair.dimension - t + b.pair.dimension
    ∀ W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver (bundleTotalSpace hMa.1 bundle)),
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) → ¬ 0 ≤ k := by
  intro ℱ covE Z_Ba ℳ bundle toE_Ba Z₀ hsq hZ_preimage htoE_comm hZ₀_sub hEb_equiv
  exact commonOpenBundle_complement_no_cycles_of_codim X A hX hx hd a b b.stableRange hMa
    ℱ covE Z_Ba ℳ bundle toE_Ba Z₀ hsq hZ_preimage htoE_comm hZ₀_sub hEb_equiv

end HodgeAtoms.Stack
