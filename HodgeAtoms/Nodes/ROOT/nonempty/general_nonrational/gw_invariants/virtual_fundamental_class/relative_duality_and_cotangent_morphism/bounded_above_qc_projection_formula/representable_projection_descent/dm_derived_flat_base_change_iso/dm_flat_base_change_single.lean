module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.def.stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_pullback_fst_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_base_change_general
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_charts_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_chart_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.etale_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_scheme_agreement
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The flat base-change mate on a single quasi-coherent module in any degree. -/
@[blueprint "dm_flat_base_change_single"]
theorem dmFlatBaseChangeSingle
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hfQCSeparated : IsRepresentableWith
      (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    (hgFlat : IsRepresentableWith (HoldsViaSome @Flat) g) :
      ∀ (n : ℤ) (M : SheafOfModules.{u + 1} (O(X))), M.IsQuasicoherent →
        IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)) := by
  intro n M hM
  let P := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  -- Quasi-coherent cohomology is preserved by the derived direct image of a
  -- quasi-compact separated scheme-representable morphism, on a single sheaf.
  -- The second projection is again quasi-compact separated and scheme-representable.
  have hqQCSeparated : IsRepresentableWith
      (fun _ _ r => IsQuasiCompactHom r ∧ IsSeparatedHom r) q := by
    refine ⟨P.isGroupoid, T.isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfQCSeparated.2.2 V (v.vcomp g)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V =>
        IsQuasiCompactHom a.2 ∧ IsSeparatedHom a.2) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hqScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) q := by
    refine ⟨P.isGroupoid, T.isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfScheme.2.2 V (v.vcomp g)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V =>
        Functor.IsRepresentable a.1) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hSingleQC : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
        M)).IsQuasicoherent := by
    intro i
    have hge : ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
        M).IsGE n := inferInstance
    have hle : ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
        M).IsLE n := inferInstance
    haveI : CategoryTheory.Limits.HasBinaryProducts
        (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts X hX
    by_cases hi : i = n
    · rw [hi]
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso
          (SheafOfModules.{u + 1} (O(X))) n).app M).symm hM
    · have hz : CategoryTheory.Limits.IsZero
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) i).obj
            ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)) := by
        rcases lt_or_gt_of_ne hi with h | h
        · exact DerivedCategory.isZero_of_isGE _ n i h
        · exact DerivedCategory.isZero_of_isLE _ n i h
      exact (Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
        hz).nonempty_quasicoherentData.some.isQuasicoherent
  have hqcF := dmDirectImage_homology_isQuasicoherent f hX hS hfQCSeparated hfScheme _ hSingleQC
  have hqcLp : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(P))) i).obj
      ((dmStackDerivedPullback p hX hP).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
          M))).IsQuasicoherent :=
    dmFlatPullbackFstPreservesQcoh f g hX hS hT hP hgFlat _ hSingleQC
  have hqcQ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(T))) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hT hP)).obj
        ((dmStackDerivedPullback p hX hP).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
            M)))).IsQuasicoherent :=
    dmDirectImage_homology_isQuasicoherent q hP hT hqQCSeparated hqScheme _ hqcLp
  -- Source and target of the comparison have quasi-coherent homology.
  have hqcSrc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(T))) i).obj
      ((Sheaf.ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism g hS hT)).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
            M)))).IsQuasicoherent := by
    intro i
    unfold DerivedCategory.homologyFunctor at hqcF ⊢
    rw [← dmStackDerivedPullback_eq g hS hT]
    exact stacksTag08F4DerivedPullbackQcoh g hS hT _ hqcF i
  -- An étale atlas of `T` from its Deligne--Mumford structure.
  obtain ⟨W, aW, haEt, haSurj⟩ := hT.exists_etale_atlas
  have haSmooth : IsRepresentableWith (HoldsViaSome @Smooth) aW := by
    refine ⟨haEt.1, haEt.2.1, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := haEt.2.2 V v
    refine ⟨R, ?_⟩
    rw [holdsViaSome_iff_exists] at hR ⊢
    obtain ⟨π, hπ⟩ := hR
    refine ⟨π, ?_⟩
    haveI := hπ
    infer_instance
  let atlasT : SmoothAtlas T.toSchPseudofunctor :=
    { U := W, map := aW, isSmooth := haSmooth, isSurjective := haSurj }
  have hW : IsDeligneMumford (schemeStack W) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
  let k : StackInGroupoids.Hom (schemeStack W) S := aW.vcomp g
  have hV : IsDeligneMumford (twoFibreProductStack f k) :=
    dmStackFibreProduct_isDeligneMumford f k hX hS hW
  have hQ : IsDeligneMumford (twoFibreProductStack q aW) :=
    dmStackFibreProduct_isDeligneMumford q aW hP hT hW
  -- The comparison for the chart square over the atlas, and the étale base
  -- change of `q` along the atlas, are invertible.
  have hkFlat : IsRepresentableWith (HoldsViaSome @Flat) k :=
    compositionRepresentable_of_comp
      (fun {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (ha : Etale a) (hb : Flat b) => by
        haveI := ha
        haveI := hb
        infer_instance) aW g haEt hgFlat
  have hcompFk : IsIso ((dmDerivedBaseChangeComparison f k hX hS hW hV).app
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)) :=
    dmSchemeTargetFlatBaseChange_isIso f k hX hS hW hV hfQCSeparated hfScheme hkFlat _
      hSingleQC
  have hqcLp' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(P))) i).obj
      ((Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism p hX hP)).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj
          M))).IsQuasicoherent := by
    intro i
    rw [← dmStackDerivedPullback_eq]
    exact hqcLp i
  have hcompQa : IsIso ((dmDerivedBaseChangeComparison
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) aW hP hT hW hQ).app
      ((Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M))) :=
    dmEtaleBaseChangeComparison_isIso q aW hP hT hW hQ haEt hqScheme _ hqcLp'
  -- Pasting along the atlas and conservativity of its derived pullback.
  obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f g aW hX hS hT hW hP hQ hV
  haveI := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV hQ
  have hcA := hc ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M)
  haveI := hcompQa
  haveI := hcompFk
  have key : IsIso ((Sheaf.ringedToposTotalLeftPullback _ _
      (inducedEtaleRingedToposMorphism aW hT hW)).map
      ((dmDerivedBaseChangeComparison f g hX hS hT hP).app
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (O(X))) n).obj M))) := by
    refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ hcA.symm
    · exact hcompQa
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · infer_instance
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact hcompFk
        · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
          · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
          · infer_instance
  exact dmSmoothAtlasDerivedPullbackConservative hT atlasT hqcSrc hqcQ _
    (by rw [dmStackDerivedPullback_eq]; exact key)
end HodgeAtoms.Stack
