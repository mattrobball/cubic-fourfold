module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.big_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.set_comparison_functions
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_point_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.pullback_comparison.point_values
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.pullback_comparison_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.cover_transfer
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.etale_free
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.etale_frame_cover

/-!
# The flat pullback of the étale module of a vector bundle is its big flat module

Let `N` be a finite locally free module on the extension of a Deligne–Mumford stack `F` over a base
scheme. The pullback of the small étale module of `N` along the canonical morphism from the big flat
to the small étale ringed topos is the module on the big flat site of `F` with the sections of `N`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))

/-- Transport along an equality of rings and back. -/
theorem eqToHom_symm_apply_of_eq {X Y : CommRingCat.{1}} (h : X = Y) {x : X} {y : Y}
    (hxy : (eqToHom h).hom x = y) : (eqToHom h.symm : Y ⟶ X) y = x := by
  subst h hxy
  rfl

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

/-- Let the direct images along `v` of sheaves of sets be identified, on scheme charts, with the
restriction to the charts, so that functions on charts correspond to functions. Then the pullback of
the étale module of `N` to the big flat site is the big flat module of `N`, naturally in `N`; and the
value of the pullback of a section of `N` over a chart, at the tautological point of the chart, is the
value of the section at the chart. -/
theorem exists_flatPullback_iso_pointValue (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology (sliceExtension F)) (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj (inducedFunctor
            (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)).op ≅
        sheafToPresheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
            site.siteTopology) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj
          (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _)).op)
    (hd : ∀ A : SchemeChartEtaleObjectData (sliceExtension F),
      ∃ hΓ : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
          (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
        ∀ s : globalFunctions A.object.V.obj,
          (eqToHom hΓ).hom ((d.hom.app ((sheafCompose _ (forget CommRingCat)).obj
            (site.structureSheafAsSmall.{0, 1, 1}))).app (op A)
            (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
              (structureSheafCommRing (sliceExtension F)) (site.structureSheafAsSmall.{0, 1, 1})
              v.structureMap).hom.app (op A.object)
                ((toSheafify (etaleTopology (sliceExtension F))
                  (structurePresheaf (sliceExtension F))).app (op A.object) s))) =
          ULift.up (s.1 chartPt(A))) :
    ∃ (e : ∀ (N : SheafOfModules.{0} (ringCatSheaf (StackBigFlatSite.structureSheaf
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
          (StackOver.ofSlice F hF hStk).X.isGroupoid))) (x : (sliceExtension F).CoGrothendieck),
        N.val.obj (op x) ≃+ (bigFlatModule F hF hStk site N).val.obj
          (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)))
      (t : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X,
        (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
          site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)) ≅ bigFlatModule F hF hStk site N.carrier),
      (∀ (N : _) {x x' : (sliceExtension F).CoGrothendieck} (g : x' ⟶ x) (m : N.val.obj (op x)),
        (bigFlatModule F hF hStk site N).val.map
            ((sliceExtensionTotalComparison F ⋙ AsSmall.up).map g).op (e N x m) =
          e N x' (N.val.map g.op m)) ∧
      (∀ {N N' : _} (f : N ⟶ N') (x : (sliceExtension F).CoGrothendieck) (m : N.val.obj (op x)),
        (bigFlatModuleMap F hF hStk site f).val.app _ (e N x m) = e N' x (f.val.app (op x) m)) ∧
      (∀ (N : _) (x : (sliceExtension F).CoGrothendieck)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
        (a : Scheme.Γ.obj (op x.base)) (m : N.val.obj (op x)),
        e N x ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
            (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x) from a) • m) =
          (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
              (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)) from
            (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
              (ULift.up a)) • e N x m) ∧
      (∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier),
        (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
          site.structureSheafAsSmall.{0, 1, 1} v).map ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ)) ≫ (t N').hom =
          (t N).hom ≫ bigFlatModuleMap F hF hStk site δ) ∧
      ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (sliceExtension F))
        (P : (v.geometric.L.obj ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
          (yoneda.obj A.object))).obj.obj (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)))
        (_ : (geometricChartComparison (inducedFunctor
            (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object))
            (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _))
            v.geometric d A).hom.app (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) P =
          ((sheafificationAdjunction _ (Type 1)).unit.app (yoneda.obj
            ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A))).app
              (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (𝟙 _))
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object)),
        (t N).hom.val.app (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A))
          (modulePullbackPointValue v ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)) P
                (stackFiniteLocallyFree_toEtaleSection N (op A.object) s)) =
          e N.carrier (etaleElemToCoGroth (Y := (StackOver.ofSlice F hF hStk).X) A.object
            chartPt(A)) (s.1 chartPt(A)) := by
  let p := inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)
  let q := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _)
  have : p.IsCoverDense (etaleTopology (sliceExtension F)) := schemeChart_coverDense _
  have hdat : ∀ A, Nonempty (ChartSliceData (structureSheafCommRing (sliceExtension F))
      (site.structureSheafAsSmall.{0, 1, 1}) v (p.obj A) (q.obj A)
      (geometricChartComparison p q v.geometric d A)) := fun A =>
    haveI := geometricChartComparison_isIso p q v.geometric d A
    chartSliceData_nonempty _ _ v (p.obj A) (q.obj A) (geometricChartComparison p q v.geometric d A)
  obtain ⟨σ, hσn, hσe, hσx, hσv⟩ := exists_pullbackSection_pointValue v p q d
  obtain ⟨e, her, hem, hes, γ, hγ, hβr, hβm, hβs, hβb⟩ :=
    exists_flatModule_pointSections_value F hF hStk site
  let β := fun (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
    (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) => γ N A
  have ht : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X, ∃ t :
      (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
          site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)) ⟶ bigFlatModule F hF hStk site N.carrier,
      ∀ A m, t.val.app (op (q.obj A)) (σ _ A m) = β N A m := by
    intro N
    refine hσx _ _ (fun A => (β N A).toAddMonoidHom) (fun f m => hβr N f m) fun A r m => ?_
    obtain ⟨a, rfl⟩ := (etaleFunctions_bijective (Y := (StackOver.ofSlice F hF hStk).X) A.object).2 r
    obtain ⟨hΓ, hval⟩ := hd A
    refine (hβs N A hΓ a m).trans ?_
    exact congrArg (fun z : (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
      (op (q.obj A)) => z • β N A m) (eqToHom_symm_apply_of_eq hΓ (hval a))
  choose t ht using ht
  have hiso : ∀ N, IsIso (t N) := by
    intro N
    obtain ⟨I, A, hA, hfr⟩ := exists_schemeChart_frames hDM N
    choose n s hs using hfr
    refine isIso_of_pullback_basis (t N) (fun i => (A i).object) (fun i => q.obj (A i))
      (coversTop_of_setComparison v.geometric p q d A hA)
      (fun i => geometricChartComparison p q v.geometric d (A i)) (fun i => hdat (A i)) n
      (fun i => etaleModule_over_iso_free N (A i).object (s i) (hs i))
      (fun i k => σ _ (A i) (stackFiniteLocallyFree_toEtaleSection N (op (A i).object) (s i k)))
      fun i W a => ?_
    obtain ⟨b, hb⟩ := hβb N (A i) (n i) (s i) (fun x φ => hs i _ x φ) W a
    exact ⟨b, fun k => (hb k).trans (congrArg
      ((bigFlatModule F hF hStk site N.carrier).val.map a.op) (ht N (A i) _).symm)⟩
  refine ⟨e, fun N => haveI := hiso N; asIso (t N), her, hem, hes,
    fun {N N'} δ => hσe _ _ _ _ fun A m => ?_, fun N A P hP s => ?_⟩
  · refine (congrArg ((t N').val.app (op (q.obj A))) (hσn _ A m)).trans ?_
    refine (ht N' A _).trans ((hβm δ A m).trans ?_)
    exact congrArg ((bigFlatModuleMap F hF hStk site δ).val.app (op (q.obj A))) (ht N A m).symm
  · refine (congrArg ((t N).val.app (op (q.obj A))) (hσv _ A P hP _)).symm.trans ?_
    exact (ht N A _).trans (hγ N A s)

/-- The pullback of the étale module of `N` to the big flat site is the big flat module of `N`,
naturally in `N`. -/
theorem exists_flatPullback_iso (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v) :
    ∃ t : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X,
        (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
          site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)) ≅ bigFlatModule F hF hStk site N.carrier,
      ∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier),
        (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
          site.structureSheafAsSmall.{0, 1, 1} v).map ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ)) ≫ (t N').hom =
          (t N).hom ≫ bigFlatModuleMap F hF hStk site δ := by
  obtain ⟨d, hd, -⟩ :=
    exists_setComparison_functions_chartSliceData F hF hStk site hDM v hv
  obtain ⟨-, t, -, -, -, ht, -⟩ := exists_flatPullback_iso_pointValue F hF hStk site hDM v d hd
  exact ⟨t, ht⟩

end HodgeAtoms.Stack
