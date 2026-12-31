module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.stack_vector_bundle_zero_section_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.chow_iso_push_pull
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a line bundle `L` on a separated finite-type Deligne–Mumford stack `Y` over a field `K`
with total space `V` and zero section `Z0 ≃ Y`, the flat pullback along the punctured line
bundle `πU : V \ Z0 → Y` is surjective in every degree, with kernel equal to the image of
`c₁(L) ∩ -`. -/
theorem puncturedLineBundle_flatPullback_surjective_and_ker
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    [hLet : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 1 L)
    (Z0 : ClosedSubstack (bundleTotalSpace (W := Y) hY.1 bundle).X)
    (hZ0 : ∃ e : StackOver.Hom Y (Z0.toStackOver (bundleTotalSpace (W := Y) hY.1 bundle)),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.X.toSchPseudofunctor)
        (G := (bundleTotalSpace (W := Y) hY.1 bundle).X.toSchPseudofunctor))
        (e.left.vcomp (Z0.inclusionOver (bundleTotalSpace (W := Y) hY.1 bundle)).left)
        (vectorBundleZeroSectionOver Y hY.1 L bundle).left)) :
    let V := bundleTotalSpace (W := Y) hY.1 bundle
    let U := (Z0.openComplement V).1
    let j := (Z0.openComplement V).2
    let π := bundleProj (W := Y) hY.1 bundle
    let πU : StackOver.Hom U Y :=
      Over.homMk (j.left ≫ π.left) (by rw [Category.assoc, Over.w π, Over.w j])
    ∃ (hU : IsSeparatedDMFiniteType U) (hπU : IsFlatMorphismDMStacks πU.left)
      (hπUdim : IsPureRelativeDimensionDMStacks πU.left 1),
      ∀ (n : ℤ),
        Function.Surjective (rationalChowFlatPullback hU hY πU hπU 1 hπUdim (n - 1)) ∧
        ∀ x : rationalChowGroup Y.X (n - 1),
          rationalChowFlatPullback hU hY πU hπU 1 hπUdim (n - 1) x = 0 ↔
            ∃ y : rationalChowGroup Y.X n,
              firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale L) n y = x := by
  intro V U j π πU
  have hV : IsSeparatedDMFiniteType V :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase Y hY 1 L bundle
  have hπ := bundleProjection_flatPureRelativeDimension_overBase Y hY 1 L bundle
  have hπFlat : IsFlatMorphismDMStacks π.left := hπ.1
  have hπDim : IsPureRelativeDimensionDMStacks π.left 1 := hπ.2
  have hs0Proper : IsProperMorphismDMStacks hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) :=
    stackVectorBundle_zeroSection_proper Y hY L bundle hV
  obtain ⟨hZ, hU, hi, hj, hjdim, _hjopen, hloc⟩ := chowLocalizationSequence V Z0 hV
  obtain ⟨hπU, hπUdim, _⟩ :=
    rationalChowFlatPullback_comp hU hV hY j π hj hπFlat 0 1 hjdim hπDim 0
  refine ⟨hU, hπU, hπUdim, fun n => ?_⟩
  obtain ⟨_, _, hcomp⟩ :=
    rationalChowFlatPullback_comp hU hV hY j π hj hπFlat 0 1 hjdim hπDim (n - 1)
  have hπBij : Function.Bijective (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - 1)) :=
    rationalChowVectorBundleHomotopy Y hY 1 L bundle hV hπFlat hπDim (n - 1)
  -- Extract localization exactness and surjectivity at degree `n`
  obtain ⟨hdesc, _, _, hexact, hsurjRestr⟩ := hloc n
  have hcast_eq_zero : ∀ {a b : ℤ} (h : a = b)
      (f : rationalChowGroup V.X n →ₗ[ℚ] rationalChowGroup U.X a) (v : rationalChowGroup V.X n),
      (cast (congrArg (fun d => rationalChowGroup V.X n →ₗ[ℚ] rationalChowGroup U.X d) h) f) v =
        rationalChowReindex h (f v) := by
    intro a b h f v
    subst h
    rfl
  have hreInj : ∀ {X : StackInGroupoids.{u}} {a b : ℤ} (h : a = b),
      Function.Injective (rationalChowReindex (X := X) h) := by
    intro X a b h x y hxy
    have h1 := congrArg (rationalChowReindex (X := X) h.symm) hxy
    rwa [rationalChowReindex_trans, rationalChowReindex_trans,
      rationalChowReindex_rfl, rationalChowReindex_rfl] at h1
  -- Surjectivity of `j^*` at degree `n`
  have hjSurj : Function.Surjective (rationalChowFlatPullback hU hV j hj 0 hjdim n) := by
    intro u
    obtain ⟨v, hv⟩ := hsurjRestr (rationalChowReindex (Int.add_zero n) u)
    refine ⟨v, ?_⟩
    rw [hcast_eq_zero (Int.add_zero n) _ v] at hv
    exact hreInj (Int.add_zero n) hv
  -- Surjectivity of `πU^*` at degree `n - 1`
  have h1eq : (n - 1) + ((1 : ℕ) : ℤ) = n := by omega
  have hπUSurj : Function.Surjective (rationalChowFlatPullback hU hY πU hπU 1 hπUdim (n - 1)) := by
    intro u
    have hdeg1 : (n - 1) + ((1 + 0 : ℕ) : ℤ) = ((n - 1) + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) := by omega
    have hdeg2 : ((n - 1) + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) = n + ((0 : ℕ) : ℤ) := by omega
    let u' : rationalChowGroup U.X (n + ((0 : ℕ) : ℤ)) :=
      rationalChowReindex hdeg2 (rationalChowReindex hdeg1 u)
    obtain ⟨v, hv⟩ := hjSurj u'
    obtain ⟨x, hx⟩ := hπBij.2 (rationalChowReindex h1eq.symm v)
    refine ⟨x, ?_⟩
    apply hreInj hdeg1
    rw [hcomp x, hx]
    have hpull := rationalChowFlatPullback_reindex hU hV j hj 0 hjdim h1eq.symm v
    rw [hpull]
    apply hreInj hdeg2
    rw [rationalChowReindex_trans]
    have hEq : rationalChowReindex (X := U.X) (by omega)
        (rationalChowFlatPullback hU hV j hj 0 hjdim n v) =
        rationalChowFlatPullback hU hV j hj 0 hjdim n v :=
      rationalChowReindex_rfl _
    rw [hEq, hv]
  refine ⟨hπUSurj, fun x => ?_⟩
  -- Compare `πU^* x = 0` with `j^* (reindex (π^* x)) = 0`
  let v : rationalChowGroup V.X n :=
    rationalChowReindex h1eq
      (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - 1) x)
  have hπU_zero_iff :
      rationalChowFlatPullback hU hY πU hπU 1 hπUdim (n - 1) x = 0 ↔
        rationalChowFlatPullback hU hV j hj 0 hjdim n v = 0 := by
    have hdeg1 : (n - 1) + ((1 + 0 : ℕ) : ℤ) = ((n - 1) + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) := by omega
    have hpull := rationalChowFlatPullback_reindex hU hV j hj 0 hjdim h1eq
      (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - 1) x)
    constructor
    · intro hx0
      have h1 : rationalChowFlatPullback hU hV j hj 0 hjdim ((n - 1) + ((1 : ℕ) : ℤ))
          (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - 1) x) = 0 := by
        rw [← hcomp x, hx0, map_zero]
      change rationalChowFlatPullback hU hV j hj 0 hjdim n
          (rationalChowReindex h1eq
            (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - 1) x)) = 0
      rw [hpull, h1, map_zero]
    · intro hv0
      apply hreInj hdeg1
      rw [map_zero, hcomp x]
      apply hreInj (show ((n - 1) + ((1 : ℕ) : ℤ)) + ((0 : ℕ) : ℤ) = n + ((0 : ℕ) : ℤ) by omega)
      rw [map_zero, ← hpull]
      exact hv0
  -- Compare `j^* v = 0` with `∃ z, i_* z = v`
  have hj_zero_iff :
      rationalChowFlatPullback hU hV j hj 0 hjdim n v = 0 ↔
        ∃ z : rationalChowGroup (Z0.toStackOver V).X n,
          chowProperPushforward K n hZ hV (Z0.inclusionOver V) hi z = v := by
    constructor
    · intro hv0
      exact exists_chowProperPushforward_of_openComplement_eq_zero V Z0 hV hZ hU hi hj hjdim n v hv0
    · rintro ⟨z, hz⟩
      rw [← hz]
      have hpush_eq :
          chowProperPushforward K n hZ hV (Z0.inclusionOver V) hi z =
            ((rationalChowQuotientComparison V hV n).exists.choose.toLinearMap.comp
              (((rationalEquivalenceSubspace K (Z0.toStackOver V) hZ n).mapQ
                  (rationalEquivalenceSubspace K V hV n)
                  (cyclePushforward hZ hV (Z0.inclusionOver V) hi n)
                  (Submodule.map_le_iff_le_comap.mp hdesc)).comp
                (rationalChowQuotientComparison (Z0.toStackOver V) hZ n).exists.choose.symm.toLinearMap)) z := by
        rw [chowProperPushforward_def K n hZ hV (Z0.inclusionOver V) hi]
      rw [hpush_eq]
      have h0 := hexact.apply_apply_eq_zero z
      rw [hcast_eq_zero (Int.add_zero n)] at h0
      exact hreInj (Int.add_zero n) (h0.trans (map_zero _).symm)
  -- Transport `im(i_*)` to `im((s_0)_*)` using `e : Y ≃ Z0`
  obtain ⟨e, heEquiv, ⟨heIso⟩⟩ := hZ0
  obtain ⟨heProper, heFlat, heDim⟩ := equiv_isProper_flat_pureDimensionZero hY hZ e heEquiv
  let ei : StackOver.Hom Y V := (show Y.toOver ⟶ V.toOver from e ≫ Z0.inclusionOver V)
  have heiProper : IsProperMorphismDMStacks hY hV ei :=
    dmStackProperComposition hY hZ hV e (Z0.inclusionOver V) heProper hi
  have hei_eq : ∀ y : rationalChowGroup Y.X n,
      chowProperPushforward K n hZ hV (Z0.inclusionOver V) hi
        (chowProperPushforward K n hY hZ e heProper y) =
      chowProperPushforward K n hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) hs0Proper y := by
    intro y
    have hcompP := (chowProperPushforward_comp K n hY hZ hV e (Z0.inclusionOver V) heProper hi).2
    have hcomp_app := DFunLike.congr_fun hcompP y
    have hiso_app := DFunLike.congr_fun
      (chowProperPushforward_iso_congr hY hV n ei (vectorBundleZeroSectionOver Y hY.1 L bundle)
        heiProper hs0Proper ⟨heIso⟩) y
    exact hcomp_app.symm.trans hiso_app
  have heSurj : Function.Surjective (chowProperPushforward K n hY hZ e heProper) := by
    intro z
    let y : rationalChowGroup Y.X n :=
      rationalChowReindex (Int.add_zero n) (rationalChowFlatPullback hY hZ e heFlat 0 heDim n z)
    refine ⟨y, ?_⟩
    rw [chowProperPushforward_reindex hY hZ e heProper (Int.add_zero n)]
    have hcast_r :
        rationalChowReindex (X := (Z0.toStackOver V).X) (show n + ((0 : ℕ) : ℤ) = n by simp)
          (chowProperPushforward K (n + ((0 : ℕ) : ℤ)) hY hZ e heProper
            (rationalChowFlatPullback hY hZ e heFlat 0 heDim n z)) =
        cast (congrArg (rationalChowGroup (Z0.toStackOver V).X) (show n + ((0 : ℕ) : ℤ) = n by simp))
          (chowProperPushforward K (n + ((0 : ℕ) : ℤ)) hY hZ e heProper
            (rationalChowFlatPullback hY hZ e heFlat 0 heDim n z)) := by
      rw [rationalChowReindex_apply]
    change rationalChowReindex (X := (Z0.toStackOver V).X) (show n + ((0 : ℕ) : ℤ) = n by simp)
      (chowProperPushforward K (n + ((0 : ℕ) : ℤ)) hY hZ e heProper
        (rationalChowFlatPullback hY hZ e heFlat 0 heDim n z)) = z
    rw [hcast_r]
    exact chowIso_push_pull hY hZ e heFlat heDim heProper heEquiv n z
  have him_iff :
      (∃ z : rationalChowGroup (Z0.toStackOver V).X n,
        chowProperPushforward K n hZ hV (Z0.inclusionOver V) hi z = v) ↔
      ∃ y : rationalChowGroup Y.X n,
        chowProperPushforward K n hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) hs0Proper y = v := by
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := heSurj z
      exact ⟨y, (hei_eq y).symm.trans hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨chowProperPushforward K n hY hZ e heProper y, (hei_eq y).trans hy⟩
  -- Finally apply `0^!_L` (inverse to `π^*`) and `zeroSection_selfIntersection_eq_topChern`
  rw [hπU_zero_iff, hj_zero_iff, him_iff]
  have h1cast : n - ((1 : ℕ) : ℤ) = n - 1 := by simp
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hself := zeroSection_selfIntersection_eq_topChern Y hY 1 L bundle hV hπFlat hπDim hs0Proper n y
    have hrk := (chernOperationsDMStacks_rank_one Y hY L hL (stackFiniteLocallyFree_toEtale L)
      (Iso.refl _) n y).1
    rw [← hrk, ← hself]
    have hy' : rationalChowReindex (X := V.X) (by omega : n = (n - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ))
        (chowProperPushforward K n hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) hs0Proper y) =
        rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - ((1 : ℕ) : ℤ)) x := by
      rw [hy]
      dsimp only [v]
      rw [rationalChowReindex_trans]
      have hre := rationalChowReindex_rfl (X := V.X)
        (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - 1) x)
      exact (rationalChowReindex_eq_proof _ _ _).trans hre
    have hcancel := rationalChowZeroSectionGysin_rationalChowFlatPullback Y hY 1 L bundle
      hV hπFlat hπDim (n - ((1 : ℕ) : ℤ)) x
    change rationalChowZeroSectionGysin Y hY 1 L bundle hV hπFlat hπDim (n - ((1 : ℕ) : ℤ))
        (rationalChowReindex (X := V.X) (by omega)
          (chowProperPushforward K n hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) hs0Proper y)) =
      x
    rw [hy']
    exact hcancel
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hself := zeroSection_selfIntersection_eq_topChern Y hY 1 L bundle hV hπFlat hπDim hs0Proper n y
    have hrk := (chernOperationsDMStacks_rank_one Y hY L hL (stackFiniteLocallyFree_toEtale L)
      (Iso.refl _) n y).1
    rw [hrk, hy] at hself
    have hpull := congrArg (rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - ((1 : ℕ) : ℤ))) hself
    have hcancel := rationalChowFlatPullback_rationalChowZeroSectionGysin Y hY 1 L bundle
      hV hπFlat hπDim (n - ((1 : ℕ) : ℤ))
      (rationalChowReindex (X := V.X) (by omega)
        (chowProperPushforward K n hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) hs0Proper y))
    have hpull' : rationalChowReindex (X := V.X) (by omega : n = (n - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ))
        (chowProperPushforward K n hY hV (vectorBundleZeroSectionOver Y hY.1 L bundle) hs0Proper y) =
        rationalChowFlatPullback hV hY π hπFlat 1 hπDim (n - ((1 : ℕ) : ℤ)) x :=
      hcancel.symm.trans hpull
    have hrew := congrArg (rationalChowReindex (X := V.X) (by omega : (n - ((1 : ℕ) : ℤ)) + ((1 : ℕ) : ℤ) = n)) hpull'
    rw [rationalChowReindex_trans, rationalChowReindex_rfl] at hrew
    exact hrew

/-- Iterated tower corollary: for an `r`-step tower `Z_r → Z_{r-1} → … → Z_0` of separated
finite-type Deligne–Mumford stacks where each step `p_i : Z_{i+1} → Z_i` has surjective flat
pullback with kernel `im(c₁(q_i^* M_i))`, the composite flat pullback `q_r^* : CH_m(Z_0)_ℚ →
CH_{m + r}(Z_r)_ℚ` is surjective with kernel `⨆ i, range(c₁(M_i))`. -/
theorem puncturedLineBundle_tower_exact
    {K : Type u} [Field K] :
    ∀ (r : ℕ)
      (Z : Fin (r + 1) → StackOver (Spec (CommRingCat.of K)))
      (hZ : ∀ k : Fin (r + 1), IsSeparatedDMFiniteType (Z k))
      (M : Fin r → StackFiniteLocallyFreeModule (Z 0).X)
      [∀ i : Fin r, TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (Z 0).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale (M i))]
      (q : ∀ k : Fin (r + 1), StackOver.Hom (Z k) (Z 0))
      (hqFlat : ∀ k : Fin (r + 1), IsFlatMorphismDMStacks (q k).left)
      (hqDim : ∀ k : Fin (r + 1), IsPureRelativeDimensionDMStacks (q k).left (k : ℕ))
      (_hq0 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z 0).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
        (q 0).left (𝟙 (StackOver.toOver (Z 0)) : StackOver.Hom (Z 0) (Z 0)).left)
      (p : ∀ i : Fin r, StackOver.Hom (Z i.succ) (Z i.castSucc))
      (hpFlat : ∀ i : Fin r, IsFlatMorphismDMStacks (p i).left)
      (hpDim : ∀ i : Fin r, IsPureRelativeDimensionDMStacks (p i).left 1)
      (_hcomp : ∀ i : Fin r,
        @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (Z i.succ).X.toSchPseudofunctor) (G := (Z 0).X.toSchPseudofunctor))
          ((p i).left ≫ (q i.castSucc).left) (q i.succ).left)
      (M' : ∀ i : Fin r, StackFiniteLocallyFreeModule (Z i.castSucc).X)
      [∀ i : Fin r, TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (Z i.castSucc).X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (M' i))]
      (_hM'iso : ∀ i : Fin r,
        Nonempty (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (q i.castSucc).left (M i)) ≅
          stackFiniteLocallyFree_toEtale (M' i)))
      (_hstep : ∀ (i : Fin r) (d : ℤ),
        Function.Surjective
          (rationalChowFlatPullback (hZ i.succ) (hZ i.castSucc) (p i) (hpFlat i) 1 (hpDim i) (d - 1)) ∧
        ∀ x : rationalChowGroup (Z i.castSucc).X (d - 1),
          rationalChowFlatPullback (hZ i.succ) (hZ i.castSucc) (p i) (hpFlat i) 1 (hpDim i) (d - 1) x = 0 ↔
            ∃ y : rationalChowGroup (Z i.castSucc).X d,
              firstChernChowOperation (Z i.castSucc) (hZ i.castSucc)
                (stackFiniteLocallyFree_toEtale (M' i)) d y = x)
      (m : ℤ),
      Function.Surjective
        (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
          (hqFlat (Fin.last r)) r (hqDim (Fin.last r)) m) ∧
      LinearMap.ker
        (rationalChowFlatPullback (hZ (Fin.last r)) (hZ 0) (q (Fin.last r))
          (hqFlat (Fin.last r)) r (hqDim (Fin.last r)) m) =
        ⨆ i : Fin r, LinearMap.range
          ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
            (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale (M i)) (m + 1))) := by
  intro r
  have hreInj : ∀ {X : StackInGroupoids.{u}} {a b : ℤ} (h : a = b),
      Function.Injective (rationalChowReindex (X := X) h) := by
    intro X a b h x y hxy
    have h1 := congrArg (rationalChowReindex (X := X) h.symm) hxy
    rwa [rationalChowReindex_trans, rationalChowReindex_trans,
      rationalChowReindex_rfl, rationalChowReindex_rfl] at h1
  induction r with
  | zero =>
    intro Z hZ M _ q hqFlat hqDim hq0 p hpFlat hpDim hcomp M' _ hM'iso hstep m
    obtain ⟨hidFlat, hidDim, _⟩ := rationalChowFlatPullback_id (Z 0) (hZ 0)
    have hq_eq := dmFlatPullbackIsoInvariance (hZ 0) (hZ 0) (q 0) (𝟙 (StackOver.toOver (Z 0)))
      hq0 (hqFlat 0) hidFlat 0 (hqDim 0) hidDim m
    change Function.Surjective (rationalChowFlatPullback (hZ 0) (hZ 0) (q 0) (hqFlat 0) 0 (hqDim 0) m) ∧
      LinearMap.ker (rationalChowFlatPullback (hZ 0) (hZ 0) (q 0) (hqFlat 0) 0 (hqDim 0) m) = _
    rw [hq_eq]
    constructor
    · intro y
      refine ⟨rationalChowReindex (Int.add_zero m) y, ?_⟩
      rw [rationalChowFlatPullback_id_eq_reindex (hZ 0) hidFlat hidDim m]
      rw [rationalChowReindex_trans, rationalChowReindex_rfl]
    · ext x
      simp only [LinearMap.mem_ker, iSup_of_empty, Submodule.mem_bot]
      rw [rationalChowFlatPullback_id_eq_reindex (hZ 0) hidFlat hidDim m]
      constructor
      · intro hx
        exact hreInj (Int.add_zero m).symm (hx.trans (map_zero _).symm)
      · intro hx
        rw [hx, map_zero]
  | succ r ih =>
    intro Z hZ M hMet q hqFlat hqDim hq0 p hpFlat hpDim hcomp M' hM'et hM'iso hstep m
    -- Apply IH to the prefix `0, ..., r` at both degrees `m` and `m + 1`
    have hih_m := @ih (fun k => Z k.castSucc) (fun k => hZ k.castSucc)
      (fun i => M i.castSucc) (fun i => hMet i.castSucc)
      (fun k => q k.castSucc) (fun k => hqFlat k.castSucc) (fun k => hqDim k.castSucc)
      hq0 (fun i => p i.castSucc) (fun i => hpFlat i.castSucc) (fun i => hpDim i.castSucc)
      (fun i => hcomp i.castSucc) (fun i => M' i.castSucc) (fun i => hM'et i.castSucc)
      (fun i => hM'iso i.castSucc) (fun i d => hstep i.castSucc d) m
    have hih_m1 := @ih (fun k => Z k.castSucc) (fun k => hZ k.castSucc)
      (fun i => M i.castSucc) (fun i => hMet i.castSucc)
      (fun k => q k.castSucc) (fun k => hqFlat k.castSucc) (fun k => hqDim k.castSucc)
      hq0 (fun i => p i.castSucc) (fun i => hpFlat i.castSucc) (fun i => hpDim i.castSucc)
      (fun i => hcomp i.castSucc) (fun i => M' i.castSucc) (fun i => hM'et i.castSucc)
      (fun i => hM'iso i.castSucc) (fun i d => hstep i.castSucc d) (m + 1)
    -- Relate `q (Fin.last (r + 1))` to `p (Fin.last r) ≫ q (Fin.last r).castSucc`
    let iL : Fin (r + 1) := Fin.last r
    have hsurj_r :
        Function.Surjective (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
          (hqFlat iL.castSucc) r (hqDim iL.castSucc) m) :=
      hih_m.1
    have hsurj_r1 :
        Function.Surjective (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
          (hqFlat iL.castSucc) r (hqDim iL.castSucc) (m + 1)) :=
      hih_m1.1
    have hker_r :
        LinearMap.ker (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
            (hqFlat iL.castSucc) r (hqDim iL.castSucc) m) =
          ⨆ i : Fin r, LinearMap.range
            ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
              (firstChernChowOperation (Z 0) (hZ 0)
                (stackFiniteLocallyFree_toEtale (M i.castSucc)) (m + 1))) :=
      hih_m.2
    let pq : StackOver.Hom (Z (Fin.last (r + 1))) (Z 0) :=
      Over.homMk ((p iL).left ≫ (q iL.castSucc).left)
        (by rw [Category.assoc, Over.w (q iL.castSucc), Over.w (p iL)]; rfl)
    obtain ⟨hpqFlat, hpqDim, hpqComp⟩ :=
      rationalChowFlatPullback_comp (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (hZ 0)
        (p iL) (q iL.castSucc) (hpFlat iL) (hqFlat iL.castSucc) 1 r (hpDim iL) (hqDim iL.castSucc) m
    have hq_last_eq := dmFlatPullbackIsoInvariance (hZ (Fin.last (r + 1))) (hZ 0)
      pq (q (Fin.last (r + 1))) (hcomp iL) hpqFlat (hqFlat (Fin.last (r + 1)))
      (r + 1) hpqDim (hqDim (Fin.last (r + 1))) m
    have hcomp_m : ∀ x : rationalChowGroup (Z 0).X m,
        rationalChowReindex (X := (Z (Fin.last (r + 1))).X)
          (show m + ((r + 1 : ℕ) : ℤ) = (m + (r : ℤ)) + (1 : ℤ) by omega)
          (rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
            (hqFlat (Fin.last (r + 1))) (r + 1) (hqDim (Fin.last (r + 1))) m x) =
        rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
          (hpFlat iL) 1 (hpDim iL) (m + (r : ℤ))
          (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
            (hqFlat iL.castSucc) r (hqDim iL.castSucc) m x) := by
      intro x
      rw [← hq_last_eq]
      exact hpqComp x
    -- Step exactness at degree `d = m + r + 1` (so `d - 1 = m + r`)
    have hstep_last := hstep iL (m + (r : ℤ) + 1)
    have hsub_add : m + (r : ℤ) + 1 - 1 = m + (r : ℤ) := add_sub_cancel_right (m + (r : ℤ)) 1
    constructor
    · -- Surjectivity of `q (Fin.last (r + 1))^*`
      intro u
      let u' : rationalChowGroup (Z (Fin.last (r + 1))).X ((m + (r : ℤ) + 1 - 1) + (1 : ℤ)) :=
        rationalChowReindex (by omega) u
      obtain ⟨v, hv⟩ := hstep_last.1 u'
      obtain ⟨x, hx⟩ := hsurj_r (rationalChowReindex hsub_add v)
      refine ⟨x, ?_⟩
      apply hreInj (show m + ((r + 1 : ℕ) : ℤ) = (m + (r : ℤ)) + (1 : ℤ) by omega)
      rw [hcomp_m x, hx]
      have hre := rationalChowFlatPullback_reindex (hZ (Fin.last (r + 1))) (hZ iL.castSucc)
        (p iL) (hpFlat iL) 1 (hpDim iL) hsub_add v
      rw [hre, hv]
      dsimp only [u']
      rw [rationalChowReindex_trans]
    · -- Kernel of `q (Fin.last (r + 1))^*`
      ext x
      rw [LinearMap.mem_ker]
      have hzero_iff :
          rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ 0) (q (Fin.last (r + 1)))
            (hqFlat (Fin.last (r + 1))) (r + 1) (hqDim (Fin.last (r + 1))) m x = 0 ↔
          rationalChowFlatPullback (hZ (Fin.last (r + 1))) (hZ iL.castSucc) (p iL)
            (hpFlat iL) 1 (hpDim iL) (m + (r : ℤ) + 1 - 1)
            (rationalChowReindex hsub_add.symm
              (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
                (hqFlat iL.castSucc) r (hqDim iL.castSucc) m x)) = 0 := by
        have hre := rationalChowFlatPullback_reindex (hZ (Fin.last (r + 1))) (hZ iL.castSucc)
          (p iL) (hpFlat iL) 1 (hpDim iL) hsub_add.symm
          (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
            (hqFlat iL.castSucc) r (hqDim iL.castSucc) m x)
        rw [hre]
        constructor
        · intro hx0
          have h1 := hcomp_m x
          rw [hx0, map_zero] at h1
          rw [← h1, map_zero]
        · intro hx0
          apply hreInj (show m + ((r + 1 : ℕ) : ℤ) = (m + (r : ℤ)) + (1 : ℤ) by omega)
          rw [map_zero, hcomp_m x]
          exact hreInj (by omega) (hx0.trans (map_zero _).symm)
      -- Split `⨆ i : Fin (r + 1)` into `(⨆ i : Fin r) ⊔ last`
      have hsup_split :
          (⨆ i : Fin (r + 1), LinearMap.range
              ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
                (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale (M i)) (m + 1)))) =
          (⨆ i : Fin r, LinearMap.range
              ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
                (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale (M i.castSucc)) (m + 1)))) ⊔
            LinearMap.range
              ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
                (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale (M iL)) (m + 1))) := by
        apply le_antisymm
        · refine iSup_le fun i => ?_
          refine Fin.lastCases ?_ ?_ i
          · exact le_sup_right
          · intro j
            exact le_trans (le_iSup (fun j : Fin r => LinearMap.range
              ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
                (firstChernChowOperation (Z 0) (hZ 0)
                  (stackFiniteLocallyFree_toEtale (M j.castSucc)) (m + 1)))) j) le_sup_left
        · refine sup_le (iSup_le fun j => ?_) ?_
          · exact le_iSup (fun i : Fin (r + 1) => LinearMap.range
              ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
                (firstChernChowOperation (Z 0) (hZ 0)
                  (stackFiniteLocallyFree_toEtale (M i)) (m + 1)))) j.castSucc
          · exact le_iSup (fun i : Fin (r + 1) => LinearMap.range
              ((rationalChowReindex (X := (Z 0).X) (add_sub_cancel_right m 1)).comp
                (firstChernChowOperation (Z 0) (hZ 0)
                  (stackFiniteLocallyFree_toEtale (M i)) (m + 1)))) iL
      rw [hzero_iff, (hstep_last.2 _), hsup_split, ← hker_r, Submodule.mem_sup]
      -- Commutation of `c_1(M_r)` with `q_r^*`
      have hcomm_c1 : ∀ z : rationalChowGroup (Z 0).X (m + 1),
          firstChernChowOperation (Z iL.castSucc) (hZ iL.castSucc)
            (stackFiniteLocallyFree_toEtale (M' iL)) (m + (r : ℤ) + 1)
            (rationalChowReindex (by omega : (m + 1) + (r : ℤ) = m + (r : ℤ) + 1)
              (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
                (hqFlat iL.castSucc) r (hqDim iL.castSucc) (m + 1) z)) =
          rationalChowReindex hsub_add.symm
            (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
              (hqFlat iL.castSucc) r (hqDim iL.castSucc) m
              (rationalChowReindex (add_sub_cancel_right m 1)
                (firstChernChowOperation (Z 0) (hZ 0)
                  (stackFiniteLocallyFree_toEtale (M iL)) (m + 1) z))) := by
        intro z
        have hfc := firstChernChowOperation_flatPullback_reindex (hZ iL.castSucc) (hZ 0)
          (q iL.castSucc) (hqFlat iL.castSucc) r (hqDim iL.castSucc) (M iL) (M' iL) (hM'iso iL)
          (m := m + 1) (l := m + (r : ℤ) + 1 - 1) (by omega) (by omega) z
        have hre_fc : ∀ {a b : ℤ} (h : a = b) (w : rationalChowGroup (Z iL.castSucc).X a),
            firstChernChowOperation (Z iL.castSucc) (hZ iL.castSucc)
              (stackFiniteLocallyFree_toEtale (M' iL)) b (rationalChowReindex h w) =
            rationalChowReindex (by omega : a - 1 = b - 1)
              (firstChernChowOperation (Z iL.castSucc) (hZ iL.castSucc)
                (stackFiniteLocallyFree_toEtale (M' iL)) a w) := by
          intro a b h w
          subst h
          simp [rationalChowReindex_rfl]
        rw [hre_fc, hfc]
        have hre_pb := rationalChowFlatPullback_reindex (hZ iL.castSucc) (hZ 0)
          (q iL.castSucc) (hqFlat iL.castSucc) r (hqDim iL.castSucc) (add_sub_cancel_right m 1)
          (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale (M iL)) (m + 1) z)
        rw [hre_pb, rationalChowReindex_trans]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨z, hz⟩ := hsurj_r1 (rationalChowReindex (by omega) y)
        have hy_eq : y = rationalChowReindex (by omega : (m + 1) + (r : ℤ) = m + (r : ℤ) + 1)
            (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
              (hqFlat iL.castSucc) r (hqDim iL.castSucc) (m + 1) z) := by
          rw [hz, rationalChowReindex_trans, rationalChowReindex_rfl]
        rw [hy_eq, hcomm_c1 z] at hy
        have hq_eq_z := hreInj hsub_add.symm hy
        let w : rationalChowGroup (Z 0).X m :=
          rationalChowReindex (add_sub_cancel_right m 1)
            (firstChernChowOperation (Z 0) (hZ 0) (stackFiniteLocallyFree_toEtale (M iL)) (m + 1) z)
        refine ⟨x - w, ?_, w, ⟨z, rfl⟩, sub_add_cancel x w⟩
        rw [LinearMap.mem_ker, map_sub, hq_eq_z, sub_self]
      · rintro ⟨x₁, hx₁, x₂, ⟨z, rfl⟩, rfl⟩
        rw [LinearMap.mem_ker] at hx₁
        refine ⟨rationalChowReindex (by omega : (m + 1) + (r : ℤ) = m + (r : ℤ) + 1)
          (rationalChowFlatPullback (hZ iL.castSucc) (hZ 0) (q iL.castSucc)
            (hqFlat iL.castSucc) r (hqDim iL.castSucc) (m + 1) z), ?_⟩
        rw [hcomm_c1 z, map_add, hx₁, zero_add]
        rfl

end HodgeAtoms.Stack
