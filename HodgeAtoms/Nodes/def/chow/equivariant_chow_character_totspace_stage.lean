module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace_mixed_bundle
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.stack_vector_bundle_zero_section_proper
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))

/-- On the mixed spaces of the character total space over `X`, pullback along the projection
is injective and pushforward along the zero section is pullback of the first Chern class of
the character line. -/
theorem mixedQuotient_characterTotSpace_stage
    (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    {C : StackOver (Spec (CommRingCat.of k))} (c : StackOver.Hom C BT) :
    let L := equivariantChowCharacterTotSpace X χ
    let MX := StackOver.twoFibreProduct (stackActionQuotientForget Tgrp X.stack X.action) c
    let ML := StackOver.twoFibreProduct (stackActionQuotientForget Tgrp L.stack L.action) c
    let mP : StackOver.Hom ML MX := stackActionMixedQuotientMapAlong Tgrp L.stack L.action c
      X.stack X.action (equivariantChowCharacterTotSpaceProj X χ)
    let mS : StackOver.Hom MX ML := stackActionMixedQuotientMapAlong Tgrp X.stack X.action c
      L.stack L.action (equivariantChowCharacterTotSpaceZero X χ)
    let E := stackFiniteLocallyFree_pullback
      (StackOver.twoFibreProductFst (stackActionQuotientForget Tgrp X.stack X.action) c).left
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))
    ∀ (hMX : IsSeparatedDMFiniteType MX) (hML : IsSeparatedDMFiniteType ML)
      (hflat : IsFlatMorphismDMStacks mP.left) (hdim : IsPureRelativeDimensionDMStacks mP.left 1)
      (hsm : IsProperMorphismDMStacks hMX hML mS)
      (hr : ∀ (x : MX.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E.pullback x).rank t = 1),
      (∀ d : ℤ, Function.Injective
        (rationalChowFlatPullback hML hMX mP hflat 1 hdim d)) ∧
      (∀ (d : ℤ) (α : rationalChowGroup MX.X d),
        chowProperPushforward k d hMX hML mS hsm α =
          rationalChowReindex
            (show d - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = d by omega)
            (rationalChowFlatPullback hML hMX mP hflat 1 hdim (d - ((1 : ℕ) : ℤ))
              (chernOperationsDMStacks MX hMX E 1 hr 1 d α))) := by
  intro L MX ML mP mS E hMX hML hflat hdim hsm hr
  obtain ⟨bundle, φ, hφ, ⟨jP⟩, ⟨jS⟩⟩ :=
    exists_mixedQuotient_characterTotSpace_bundle X χ c hMX.1
  have hV : IsSeparatedDMFiniteType (bundleTotalSpace hMX.1 bundle) :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase MX hMX 1 E bundle
  obtain ⟨hπF, hπD⟩ := bundleProjection_flatPureRelativeDimension_overBase MX hMX 1 E bundle
  obtain ⟨hφP, -, -⟩ := equiv_isProper_flat_pureDimensionZero hML hV φ hφ
  have hs0 := stackVectorBundle_zeroSection_proper MX hMX E bundle hV
  have hpull : ∀ (e : ℤ) (y : rationalChowGroup MX.X e),
      rationalChowFlatPullback hV hMX (bundleProj hMX.1 bundle) hπF 1 hπD e y =
        chowProperPushforward k (e + ((1 : ℕ) : ℤ)) hML hV φ hφP
          (rationalChowFlatPullback hML hMX mP hflat 1 hdim e y) := fun e y =>
    rationalChowFlatPullback_eq_pushforward_of_equiv hML hV hMX φ hφ hφP
      (bundleProj hMX.1 bundle) mP ⟨jP⟩ hπF hflat 1 hπD hdim e y
  have hbij : ∀ e : ℤ, Function.Bijective
      (rationalChowFlatPullback hV hMX (bundleProj hMX.1 bundle) hπF 1 hπD e) :=
    fun e => rationalChowVectorBundleHomotopy MX hMX 1 E bundle hV hπF hπD e
  refine ⟨fun e a b hab => (hbij e).1 (by rw [hpull, hpull, hab]), fun d α => ?_⟩
  obtain ⟨ψ, hψ, -, ⟨hψ2⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv φ hφ
  obtain ⟨hψP, -, -⟩ := equiv_isProper_flat_pureDimensionZero hV hML ψ hψ
  have hinj : ∀ e : ℤ, Function.Injective (chowProperPushforward k e hML hV φ hφP) := by
    intro e
    have hid := dmStackProperIdentity ML hML
    have h1 := chowProperPushforward_comp_eq_of_iso hML hV hML φ ψ
      (show StackOver.Hom ML ML from 𝟙 (StackOver.toOver ML)) hφP hψP hid
      ⟨hψ2.trans (Iso.refl _)⟩ e
    have h2 := (chowProperPushforward_id k e hML).2
    have h3 := h2.symm.trans h1
    intro a b hab
    have ha := LinearMap.congr_fun h3 a
    have hb := LinearMap.congr_fun h3 b
    simp only [LinearMap.id_apply, LinearMap.comp_apply] at ha hb
    rw [ha, hb, hab]
  have hz := zeroSection_selfIntersection_eq_topChern MX hMX 1 E bundle hV hπF hπD hs0 d α
  have hdef := rationalChowZeroSectionGysin_def MX hMX 1 E bundle hV hπF hπD
    (d - ((1 : ℕ) : ℤ))
  have h2 := (LinearEquiv.symm_apply_eq _).1 ((LinearMap.congr_fun hdef _).symm.trans hz)
  change rationalChowReindex _ (chowProperPushforward k d hMX hV
      (vectorBundleZeroSectionOver MX hMX.1 E bundle) hs0 α) =
    rationalChowFlatPullback hV hMX (bundleProj hMX.1 bundle) hπF 1 hπD (d - ((1 : ℕ) : ℤ))
      (chernOperationsDMStacks MX hMX E 1 hr 1 d α) at h2
  have hzero := chowProperPushforward_comp_eq_of_iso hMX hML hV mS φ
    (vectorBundleZeroSectionOver MX hMX.1 E bundle) hsm hφP hs0
    ⟨jS.trans (eqToIso (by
      exact (vectorBundleZeroSectionOver_left MX hMX.1 E bundle).symm))⟩ d
  rw [hzero, LinearMap.comp_apply, hpull, ← chowProperPushforward_reindex hML hV φ hφP] at h2
  have h3 := hinj _ h2
  rw [← h3, rationalChowReindex_trans, rationalChowReindex_rfl]

end HodgeAtoms.Stack
