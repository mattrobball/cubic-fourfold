module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.def.stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_flat_pullback_fst_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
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

public noncomputable section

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

/-- Separatedness of the chart morphism over an isomorphism. -/
private theorem isSeparatedHom_yoneda_preimage_of_iso_over {T Cc : Scheme.{u}}
    {F₀ F : SchemePresheaf.{u}} {q₀ : F₀ ⟶ yoneda.obj T} {q : F ⟶ yoneda.obj T}
    (e₀ : F₀ ≅ F) (e : F ≅ yoneda.obj Cc) (he₀ : e₀.hom ≫ q = q₀)
    (h : IsSeparatedHom q₀) :
    IsSeparatedHom (yoneda.map (yoneda.preimage (e.inv ≫ q))) := by
  have hq : e₀.inv ≫ q₀ = q := by
    rw [← he₀, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hEq : yoneda.map (yoneda.preimage (e.inv ≫ q)) =
      (e.inv ≫ e₀.inv) ≫ q₀ := by
    rw [yoneda.map_preimage, ← hq, ← Category.assoc]
  haveI : IsIso (e.inv ≫ e₀.inv) := inferInstance
  haveI : Mono (e.inv ≫ e₀.inv) := IsIso.mono_of_iso _
  rw [hEq]
  exact isSeparatedHom_comp_of_mono (e.inv ≫ e₀.inv) q₀ h


/-- The scheme chart of a quasi-compact separated representable morphism is
quasi-compact and quasi-separated. -/
private theorem schemeChartQuasiCompactAndSeparated {T Cc : Scheme.{u}}
    {F₀ F : SchemePresheaf.{u}} {q₀ : F₀ ⟶ yoneda.obj T} {q : F ⟶ yoneda.obj T}
    (e₀ : F₀ ≅ F) (e : F ≅ yoneda.obj Cc) (he₀ : e₀.hom ≫ q = q₀)
    (h : IsQuasiCompactHom q₀ ∧ IsSeparatedHom q₀) :
    QuasiCompact (yoneda.preimage (e.inv ≫ q)) ∧
      QuasiSeparated (yoneda.preimage (e.inv ≫ q)) := by
  have hmap : yoneda.map (yoneda.preimage (e.inv ≫ q)) =
      e.inv ≫ q := yoneda.map_preimage _
  have hmid : e.hom ≫ (e.inv ≫ q) = q := by
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hover : (e₀ ≪≫ e).hom ≫
      yoneda.map (yoneda.preimage (e.inv ≫ q)) = q₀ := by
    rw [Iso.trans_hom, hmap, Category.assoc e₀.hom e.hom (e.inv ≫ q),
      hmid, he₀]
  have hpb : ∀ {F : SchemePresheaf.{u}} (f : F ⟶ yoneda.obj T),
      pullback (yoneda.map (yoneda.preimage (e.inv ≫ q))) f ≅
        pullback q₀ f := by
    intro F f
    let forward : pullback (yoneda.map (yoneda.preimage (e.inv ≫ q))) f ⟶
        pullback q₀ f :=
      pullback.lift (pullback.fst _ _ ≫ (e₀ ≪≫ e).inv) (pullback.snd _ _)
        (by
          rw [Category.assoc, ← hover,
            ← Category.assoc (e₀ ≪≫ e).inv (e₀ ≪≫ e).hom, Iso.inv_hom_id,
            Category.id_comp]
          exact pullback.condition)
    let backward : pullback q₀ f ⟶
        pullback (yoneda.map (yoneda.preimage (e.inv ≫ q))) f :=
      pullback.lift (pullback.fst _ _ ≫ (e₀ ≪≫ e).hom) (pullback.snd _ _)
        (by rw [Category.assoc, hover]; exact pullback.condition)
    refine ⟨forward, backward, ?_, ?_⟩ <;> apply pullback.hom_ext <;>
      simp [forward, backward]
  have hqcHom : IsQuasiCompactHom
      (yoneda.map (yoneda.preimage (e.inv ≫ q))) := by
    intro V hV s
    haveI := h.1 V hV s
    exact (pointsMap_isHomeomorph (hpb (yoneda.map s)).inv).homeomorph.compactSpace
  have hsepHom : IsSeparatedHom
      (yoneda.map (yoneda.preimage (e.inv ≫ q))) :=
    isSeparatedHom_yoneda_preimage_of_iso_over e₀ e he₀ h.2
  refine ⟨?_, ?_⟩
  · exact (scheme_agreement _).2.2.2.2.2.2.1.mp hqcHom
  · haveI : IsSeparated (yoneda.preimage (e.inv ≫ q)) :=
      (scheme_agreement _).2.2.2.2.2.1.mp hsepHom
    infer_instance



/-- The derived direct image of a quasi-compact separated scheme-representable morphism
preserves quasi-coherent homology, for every complex with quasi-coherent homology (in the
standard derived categories). -/
@[blueprint "dm_qcqs_direct_image_preserves_qcoh_standard"]
theorem dmDirectImage_homology_isQuasicoherent_standard
    {Y Z : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y Z)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hh : IsRepresentableWith
      (fun _ _ r => IsQuasiCompactHom r ∧ IsSeparatedHom r) h)
    (hhScheme : IsRepresentableWith (fun Z' _ _ => Functor.IsRepresentable Z') h)
    (K : @DerivedCategory (SheafOfModules.{u + 1} (O(Y))) _ _ (HasDerivedCategory.standard _))
    (hK : ∀ j : ℤ, ((@DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Y))) _ _
      (HasDerivedCategory.standard _) j).obj K).IsQuasicoherent) (i : ℤ) :
    ((@DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Z))) _ _
      (HasDerivedCategory.standard _) i).obj
      ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ (inducedEtaleRingedToposMorphism h hZ hY)
        (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) (_root_.Child1 _)).obj
          K)).IsQuasicoherent := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (O(Y))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (O(Z))) :=
    HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage
    (inducedEtaleRingedToposMorphism h hZ hY)).Additive := _root_.Child1 _
  obtain ⟨I, V, hcov, hV⟩ := schemeCharts_coversTop Z.toSchPseudofunctor
  have hloc : ∀ j : I,
      (((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Z))) i).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism h hZ hY)).obj
          K)).over (V j)).IsQuasicoherent := by
    intro j
    obtain ⟨T, t, ht, hj⟩ := hV j
    rw [hj]
    obtain ⟨R, hRrep⟩ := hhScheme.2.2 T t
    obtain ⟨Cc, ⟨r⟩⟩ := hRrep.has_representation
    have e : R.space ≅ yoneda.obj Cc := (Functor.representableByEquiv r).symm
    have hchart : QuasiCompact (yoneda.preimage (e.inv ≫ R.toBase)) ∧
        QuasiSeparated (yoneda.preimage (e.inv ≫ R.toBase)) := by
      obtain ⟨R₀, hR₀⟩ := hh.2.2 T t
      obtain ⟨e₀, he₀⟩ := space_representation_iso_over_base R₀ R
      exact schemeChartQuasiCompactAndSeparated e₀ e he₀ hR₀
    haveI := hchart.1
    haveI := hchart.2
    obtain ⟨v, hv, ⟨γ, η⟩, hγ, hcart⟩ := schemeChartPairOfRep hY hZ h t ht R e
    subst hγ
    obtain ⟨M', hin, hout⟩ := derivedChartHomology h hZ hY
      ⟨AlgSpace.ofScheme.obj T, t, ht⟩ ⟨AlgSpace.ofScheme.obj Cc, v, hv⟩ _ hcart
      K
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace (AlgSpace.ofScheme.obj Cc)).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    haveI : (normalChartSliceModules hY _).IsEquivalence :=
      normalChartSliceModules_isEquivalence_general hY ⟨AlgSpace.ofScheme.obj Cc, v, hv⟩
    haveI : (normalChartSliceModules hZ _).IsEquivalence :=
      normalChartSliceModules_isEquivalence_general hZ ⟨AlgSpace.ofScheme.obj T, t, ht⟩
    haveI : Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        ⟨AlgSpace.ofScheme.obj Cc, v, hv⟩) :=
      (sliceModuleRestriction_exact.{u + 1} _ _).1.1
    haveI : Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        ⟨AlgSpace.ofScheme.obj Cc, v, hv⟩) :=
      (sliceModuleRestriction_exact.{u + 1} _ _).1.2
    have hM' : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj
        M').IsQuasicoherent := by
      intro j
      have h1 := (etaleQCLocalityForRingSheaf Y hY _ _).1 (hK j)
        ⟨AlgSpace.ofScheme.obj Cc, v, hv⟩
      have h2 := (normalChartSliceModules_isQuasicoherent_iff hY _ _).1 h1
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso (hin j).some.symm h2
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Cc).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    have hcase : ((DerivedCategory.homologyFunctor _ i).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
          (algebraicSpaceStackMap (AlgSpace.ofScheme.map (yoneda.preimage (e.inv ≫ R.toBase)))) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Cc)))).obj M')).IsQuasicoherent := by
      exact (@DerivedCategory.homologyIn_iff _ _ _ _ _ _).mp
        (schemeEtaleDirectImagePreservesQc
          (yoneda.preimage (e.inv ≫ R.toBase)) M'
          ((@DerivedCategory.homologyIn_iff _ _ _ _ _ _).mpr hM')) i
    exact (normalChartSliceModules_isQuasicoherent_iff hZ _ _).2
      ((SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor))).prop_of_iso
        (hout i).some.symm hcase)
  haveI := hloc
  exact SheafOfModules.IsQuasicoherent.of_coversTop
    (R := ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Z))) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism h hZ hY)).obj
        K)) V hcov

/-- The derived direct image of a quasi-compact separated scheme-representable morphism
preserves quasi-coherent homology, for every complex with quasi-coherent homology. -/
@[blueprint "dm_qcqs_direct_image_preserves_qcoh"]
theorem dmDirectImage_homology_isQuasicoherent
    {Y Z : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y Z)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hh : IsRepresentableWith
      (fun _ _ r => IsQuasiCompactHom r ∧ IsSeparatedHom r) h)
    (hhScheme : IsRepresentableWith (fun Z' _ _ => Functor.IsRepresentable Z') h)
    (K : DerivedCategory (SheafOfModules.{u + 1} (O(Y))))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(Y))) j).obj K).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Z))) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism h hZ hY)).obj
        K)).IsQuasicoherent := by
  letI iY : HasDerivedCategory (SheafOfModules.{u + 1} (O(Y))) := inferInstance
  letI iZ : HasDerivedCategory (SheafOfModules.{u + 1} (O(Z))) := inferInstance
  have hessY : (@DerivedCategory.Q _ _ _ iY).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  obtain ⟨X, ⟨eXg⟩⟩ := hessY.mem_essImage K
  have hX : ∀ n : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).obj X) :=
    (homologyIn_Q_iff_complexHomology iY _ X).mp
      ((DerivedCategory.homologyIn _).prop_of_iso eXg.symm
        ((@DerivedCategory.homologyIn_iff _ _ _ iY _ _).mpr hK))
  obtain ⟨eIso⟩ := unboundedTotalDirectImage_homology_Q_obj_iso
    (inducedEtaleRingedToposMorphism h hZ hY) iY iZ
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) X i
  refine ObjectProperty.IsClosedUnderIsomorphisms.of_iso
    (eIso ≪≫ ((DerivedCategory.homologyFunctor _ i).mapIso
      ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism h hZ hY)).mapIso eXg)))
    (dmDirectImage_homology_isQuasicoherent_standard h hY hZ hh hhScheme _ ?_ i)
  exact (@DerivedCategory.homologyIn_iff _ _ _ (HasDerivedCategory.standard _) _ _).mp
    ((homologyIn_Q_iff_complexHomology (HasDerivedCategory.standard _) _ X).mpr hX)

end HodgeAtoms.Stack
