module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Flat pullback along a morphism `π : W → Y` that factors up to 2-isomorphism through a
fibrewise equivalence `W ≃ U` with the open complement `U = V \ Z` of a closed substack `Z` in a
rank-`r` vector bundle `V → Y` is injective in degree `k` whenever `Z` has no integral closed
substacks of dimension `k + r`. -/
theorem bundleOpenComplement_flatPullback_injective {K : Type u} [Field K]
    {W Y : StackOver (Spec (CommRingCat.of K))}
    (hW : IsDeligneMumford W.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack W ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack W)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (π : StackOver.Hom W Y) (hπFlat : IsFlatMorphismDMStacks π.left)
    (r : ℕ) (hπDim : IsPureRelativeDimensionDMStacks π.left r) (k : ℤ)
    (M : StackFiniteLocallyFreeModule Y.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r M)
    (Z : ClosedSubstack (bundleTotalSpace hY.1 bundle).X)
    (noCycles : ∀ W' : IntegralSubstack.IntegralClosedSubstack (Z.toStackOver (bundleTotalSpace hY.1 bundle)),
      W'.dimension = WithBot.some (Int.toNat (k + (r : ℤ)) : ℕ∞) → ¬ 0 ≤ k + (r : ℤ))
    (e : StackOver.Hom W (Z.openComplement (bundleTotalSpace hY.1 bundle)).1)
    (heEquiv : e.left.IsFiberwiseEquiv)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (e.left.vcomp ((Z.openComplement (bundleTotalSpace hY.1 bundle)).2.left.vcomp
        (bundleProj hY.1 bundle).left)) π.left) :
    Function.Injective (rationalChowFlatPullback hW hY π hπFlat r hπDim k) := by
  let V := bundleTotalSpace hY.1 bundle
  let πV := bundleProj hY.1 bundle
  have hV := bundleTotalSpace_isSeparatedDMFiniteType_overBase Y hY r M bundle
  have hπV := bundleProjection_flatPureRelativeDimension_overBase Y hY r M bundle
  -- 1. Vector bundle pullback πV^* is bijective (hence injective)
  have hπV_inj : Function.Injective (rationalChowFlatPullback hV hY πV hπV.1 r hπV.2 k) :=
    (rationalChowVectorBundleHomotopy Y hY r M bundle hV hπV.1 hπV.2 k).injective
  -- 2. Open restriction j^* : CH_{k+r}(V) → CH_{k+r}(U) is injective by localization
  obtain ⟨hZ, hU, hi, hj, hjdim, _, allDegrees⟩ := chowLocalizationSequence V Z hV
  let U := (Z.openComplement V).1
  let j := (Z.openComplement V).2
  have hj_inj : Function.Injective (rationalChowFlatPullback hU hV j hj 0 hjdim (k + (r : ℤ))) := by
    obtain ⟨_, _, _, hexact, _⟩ := allDegrees (k + (r : ℤ))
    have zeroCycle : ∀ a : rationalCycleGroupDMStack (Z.toStackOver V)
        hZ.1 hZ.2.1 hZ.2.2 (k + (r : ℤ)), a = 0 := fun a =>
      Finsupp.ext fun W' => (noCycles W'.val W'.property.1 W'.property.2).elim
    let eZ := (rationalChowQuotientComparison (Z.toStackOver V) hZ (k + (r : ℤ))).exists.choose
    have hZ_sub : Subsingleton (rationalChowGroup (Z.toStackOver V).X (k + (r : ℤ))) := by
      refine ⟨fun a b => eZ.symm.injective ?_⟩
      obtain ⟨x, hx⟩ := (rationalEquivalenceSubspace K (Z.toStackOver V) hZ (k + (r : ℤ))).mkQ_surjective
        (eZ.symm a)
      obtain ⟨y, hy⟩ := (rationalEquivalenceSubspace K (Z.toStackOver V) hZ (k + (r : ℤ))).mkQ_surjective
        (eZ.symm b)
      exact hx.symm.trans ((congrArg _ ((zeroCycle x).trans (zeroCycle y).symm)).trans hy)
    intro x y hxy
    have hdiff : rationalChowFlatPullback hU hV j hj 0 hjdim (k + (r : ℤ)) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hcast : cast (congrArg (fun d =>
        rationalChowGroup V.X (k + (r : ℤ)) →ₗ[ℚ] rationalChowGroup U.X d)
        (Int.add_zero (k + (r : ℤ))))
        (rationalChowFlatPullback hU hV j hj 0 hjdim (k + (r : ℤ))) (x - y) = 0 := by
      have hcast_apply : ∀ {m₁ m₂ : ℤ} (hm : m₁ = m₂)
          (f : rationalChowGroup V.X (k + (r : ℤ)) →ₗ[ℚ] rationalChowGroup U.X m₁)
          (a : rationalChowGroup V.X (k + (r : ℤ))),
          cast (congrArg (fun d => rationalChowGroup V.X (k + (r : ℤ)) →ₗ[ℚ] rationalChowGroup U.X d) hm) f a =
            rationalChowReindex hm (f a) := by
        intro m₁ m₂ hm f a; subst hm; rfl
      rw [hcast_apply (Int.add_zero (k + (r : ℤ))), hdiff, map_zero]
    obtain ⟨z, hz⟩ := (hexact (x - y)).mp hcast
    have hz0 : z = 0 := Subsingleton.elim z 0
    have hsub0 : x - y = 0 := hz.symm.trans (by rw [hz0, map_zero])
    exact sub_eq_zero.mp hsub0
  -- 3. Equivalence pullback e^* : CH_{k+r+0}(U) → CH_{k+r+0+0}(W) is injective
  have heProps := equiv_isProper_flat_pureDimensionZero hW hU e heEquiv
  have he_inj : Function.Injective
      (rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + (r : ℤ) + ((0 : ℕ) : ℤ))) := by
    let m₀ : ℤ := k + (r : ℤ) + ((0 : ℕ) : ℤ)
    let eU := (rationalChowQuotientComparison U hU m₀).exists.choose
    let eW := (rationalChowQuotientComparison W hW (m₀ + ((0 : ℕ) : ℤ))).exists.choose
    intro x y hxy
    have hFlat : FlatPullback K hW hU e heProps.2.1 0 heProps.2.2 m₀ (eU.symm x) =
        FlatPullback K hW hU e heProps.2.1 0 heProps.2.2 m₀ (eU.symm y) := by
      apply eW.injective
      change eW (FlatPullback K hW hU e heProps.2.1 0 heProps.2.2 m₀ (eU.symm x)) =
        eW (FlatPullback K hW hU e heProps.2.1 0 heProps.2.2 m₀ (eU.symm y))
      exact hxy
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective (rationalEquivalenceSubspace K U hU m₀) (eU.symm x)
    obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective (rationalEquivalenceSubspace K U hU m₀) (eU.symm y)
    rw [← hα, ← hβ] at hFlat
    have hpres := Submodule.map_le_iff_le_comap.mp
      (cyclePushforward_preservesRationalEquivalence K (m₀ + ((0 : ℕ) : ℤ)) hW hU e heProps.1)
    have hpush_eq :
        Submodule.mapQ (rationalEquivalenceSubspace K W hW (m₀ + ((0 : ℕ) : ℤ)))
          (rationalEquivalenceSubspace K U hU (m₀ + ((0 : ℕ) : ℤ)))
          (cyclePushforward hW hU e heProps.1 (m₀ + ((0 : ℕ) : ℤ))) hpres
          (FlatPullback K hW hU e heProps.2.1 0 heProps.2.2 m₀ (Submodule.Quotient.mk α)) =
        Submodule.mapQ (rationalEquivalenceSubspace K W hW (m₀ + ((0 : ℕ) : ℤ)))
          (rationalEquivalenceSubspace K U hU (m₀ + ((0 : ℕ) : ℤ)))
          (cyclePushforward hW hU e heProps.1 (m₀ + ((0 : ℕ) : ℤ))) hpres
          (FlatPullback K hW hU e heProps.2.1 0 heProps.2.2 m₀ (Submodule.Quotient.mk β)) :=
      congrArg _ hFlat
    erw [FlatPullback_mkQ, Submodule.mapQ_apply, Submodule.mapQ_apply] at hpush_eq
    have hcast_quot : ∀ {m₁ m₂ : ℤ} (hm : m₁ = m₂)
        (c₁ c₂ : rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2 m₁),
        (Submodule.Quotient.mk c₁ :
          rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2 m₁ ⧸ rationalEquivalenceSubspace K U hU m₁) =
        Submodule.Quotient.mk c₂ →
        (Submodule.Quotient.mk (cast (congrArg (rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2) hm) c₁) :
          rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2 m₂ ⧸ rationalEquivalenceSubspace K U hU m₂) =
        Submodule.Quotient.mk (cast (congrArg (rationalCycleGroupDMStack U hU.1 hU.2.1 hU.2.2) hm) c₂) := by
      intro m₁ m₂ hm c₁ c₂ hc; subst hm; exact hc
    have hmk_eq := hcast_quot (show m₀ + ((0 : ℕ) : ℤ) = m₀ by simp) _ _ hpush_eq
    rw [cyclePushforward_comp_flatPullback_of_isEquivalence hW hU e heEquiv
          heProps.1 heProps.2.1 heProps.2.2 m₀ α,
        cyclePushforward_comp_flatPullback_of_isEquivalence hW hU e heEquiv
          heProps.1 heProps.2.1 heProps.2.2 m₀ β] at hmk_eq
    exact eU.symm.injective (hα.symm.trans (hmk_eq.trans hβ))
  -- 4. Compare π^* with e^* ∘ j^* ∘ πV^* using composition and 2-iso invariance
  let jπV : StackOver.Hom U Y :=
    Over.homMk (j.left ≫ πV.left) (by rw [Category.assoc, Over.w πV, Over.w j])
  obtain ⟨hjπV_flat, hjπV_dim, hjπV_comp⟩ :=
    rationalChowFlatPullback_comp hU hV hY j πV hj hπV.1 0 r hjdim hπV.2 k
  let ejπV : StackOver.Hom W Y :=
    Over.homMk (e.left ≫ jπV.left) (by rw [Category.assoc, Over.w jπV, Over.w e])
  obtain ⟨hejπV_flat, hejπV_dim, hejπV_comp⟩ :=
    rationalChowFlatPullback_comp hW hU hY e jπV heProps.2.1 hjπV_flat 0 (r + 0)
      heProps.2.2 hjπV_dim k
  have hcomp_inj : Function.Injective
      (rationalChowFlatPullback hW hY ejπV hejπV_flat (r + 0 + 0) hejπV_dim k) := by
    intro x y hxy
    have h1 : rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + ((r + 0 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hY jπV hjπV_flat (r + 0) hjπV_dim k x) =
      rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + ((r + 0 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hY jπV hjπV_flat (r + 0) hjπV_dim k y) := by
      rw [← hejπV_comp x, ← hejπV_comp y, hxy]
    have hre1 : ∀ (z : rationalChowGroup Y.X k),
        rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + (r : ℤ) + ((0 : ℕ) : ℤ))
          (rationalChowReindex (show k + ((r + 0 : ℕ) : ℤ) = k + (r : ℤ) + ((0 : ℕ) : ℤ) by omega)
            (rationalChowFlatPullback hU hY jπV hjπV_flat (r + 0) hjπV_dim k z)) =
        rationalChowReindex (by omega)
          (rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + ((r + 0 : ℕ) : ℤ))
            (rationalChowFlatPullback hU hY jπV hjπV_flat (r + 0) hjπV_dim k z)) := by
      intro z
      have hcast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (w : rationalChowGroup U.X k₁),
          rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 k₂ (rationalChowReindex hk w) =
            rationalChowReindex (by rw [hk])
              (rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 k₁ w) := by
        intro k₁ k₂ hk w; subst hk; rfl
      exact hcast _ _
    have h2 : rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + (r : ℤ) + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hV j hj 0 hjdim (k + (r : ℤ))
          (rationalChowFlatPullback hV hY πV hπV.1 r hπV.2 k x)) =
      rationalChowFlatPullback hW hU e heProps.2.1 0 heProps.2.2 (k + (r : ℤ) + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hV j hj 0 hjdim (k + (r : ℤ))
          (rationalChowFlatPullback hV hY πV hπV.1 r hπV.2 k y)) := by
      rw [← hjπV_comp x, ← hjπV_comp y, hre1 x, hre1 y, h1]
    exact hπV_inj (hj_inj (he_inj h2))
  have hejπV_dim_r : IsPureRelativeDimensionDMStacks ejπV.left r :=
    (show r + 0 + 0 = r by omega) ▸ hejπV_dim
  have hcell_eq : rationalChowFlatPullback hW hY ejπV hejπV_flat r hejπV_dim_r k =
      rationalChowFlatPullback hW hY π hπFlat r hπDim k :=
    dmFlatPullbackIsoInvariance hW hY ejπV π cell hejπV_flat hπFlat r hejπV_dim_r hπDim k
  rw [← hcell_eq]
  have hcast_dim : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
      (hd₁ : IsPureRelativeDimensionDMStacks ejπV.left n₁)
      (hd₂ : IsPureRelativeDimensionDMStacks ejπV.left n₂),
      Function.Injective (rationalChowFlatPullback hW hY ejπV hejπV_flat n₁ hd₁ k) →
      Function.Injective (rationalChowFlatPullback hW hY ejπV hejπV_flat n₂ hd₂ k) := by
    intro n₁ n₂ hn hd₁ hd₂ hinj; subst hn; exact hinj
  exact hcast_dim (r + 0 + 0) r (by omega) hejπV_dim hejπV_dim_r hcomp_inj

end HodgeAtoms.Stack
