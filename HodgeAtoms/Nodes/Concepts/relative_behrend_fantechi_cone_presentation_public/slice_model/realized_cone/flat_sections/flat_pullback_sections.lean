module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.set_comparison_functions
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_iso

/-!
# Sections of the flat pullback of the étale module of a vector bundle

Let `N` be a finite locally free module on the extension of a Deligne–Mumford stack `F` over a base
scheme. The pullback of the small étale module of `N` to the big flat site of `F` has the sections
of `N` over `x` as its sections at the point of `F` given by `x`.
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

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

/-- The pullback to the big flat site of the small étale module of a finite locally free module `N`
has, at the point of `F` given by a point `x` of the extension, the sections of `N` over `x`. This is
natural in `x` and in `N`, and compatible with multiplication by functions. Here the direct images of
sheaves of sets are identified on scheme charts with the restriction to the charts, so that functions
correspond to functions. The value of a section of `N` over a chart corresponds to the value of its
pullback at the tautological point of the chart. -/
theorem exists_flatPullback_sections_pointValue (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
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
    ∃ c : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
            ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
              ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
                  (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
                    (stackFiniteLocallyFree_toEtale N)))).obj,
      (∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier),
        Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val)
            AddCommGrpCat.uliftFunctor.{1} ≫ (c N').hom =
          (c N).hom ≫ Functor.whiskerLeft (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op
            ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).map
              ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                site.structureSheafAsSmall.{0, 1, 1} v).map ((SheafOfModules.restrictScalars
                  (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
                    (stackFiniteLocallyFree_toEtaleMap δ)))).hom) ∧
      (∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (x : (sliceExtension F).CoGrothendieck)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
                x)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
        (a : Scheme.Γ.obj (op x.base)) (m : N.carrier.val.obj (op x)),
        (c N).hom.app (op x) (ULift.up ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
            (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x) from a) • m)) =
          (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
              (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
                x)) from
            (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
              (ULift.up a)) •
            (show ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
                  (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
                    (stackFiniteLocallyFree_toEtale N))).val.obj (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
                x)) from
              (c N).hom.app (op x) (ULift.up m))) ∧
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
        (c N).hom.app (op (etaleElemToCoGroth (Y := (StackOver.ofSlice F hF hStk).X) A.object
            chartPt(A))) (ULift.up (s.1 chartPt(A))) =
          modulePullbackPointValue v ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)) P
                (stackFiniteLocallyFree_toEtaleSection N (op A.object) s) := by
  obtain ⟨e, t, her, hem, hes, ht, hval⟩ :=
    exists_flatPullback_iso_pointValue F hF hStk site hDM v d hd
  let bc := sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)
  let c₀ : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X,
      N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
        bc.op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
          (bigFlatModule F hF hStk site N.carrier)).obj := fun N =>
    NatIso.ofComponents
      (fun x => AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans (e N.carrier x.unop)))
      (fun {x y} g => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        (her N.carrier g.unop (ULift.down m)).symm))
  let toSh := SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))
  refine ⟨fun N => c₀ N ≪≫ Functor.isoWhiskerLeft bc.op
    ((sheafToPresheaf _ _).mapIso (toSh.mapIso (t N).symm)), fun {N N'} δ => ?_, ?_, ?_⟩
  · have h1 : bigFlatModuleMap F hF hStk site δ ≫ (t N').inv = (t N).inv ≫
        (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
          site.structureSheafAsSmall.{0, 1, 1} v).map ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ)) := by
      rw [Iso.comp_inv_eq, Category.assoc, ht δ, Iso.inv_hom_id_assoc]
    refine NatTrans.ext (funext fun x => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m => ?_))
    refine (congrArg ((t N').inv.val.app (op (bc.obj x.unop)))
      (hem δ x.unop (ULift.down m)).symm).trans ?_
    exact congrArg (fun z : bigFlatModule F hF hStk site N.carrier ⟶ _ =>
      z.val.app (op (bc.obj x.unop)) (e N.carrier x.unop (ULift.down m))) h1
  · intro N x h a m
    refine (congrArg ((t N).inv.val.app (op (bc.obj x))) (hes N.carrier x h a m)).trans ?_
    exact map_smul ((t N).inv.val.app (op (bc.obj x))).hom _ _
  · intro N A P hP s
    refine (congrArg ((t N).inv.val.app (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)))
      (hval N A P hP s)).symm.trans ?_
    exact congrArg (fun z : (Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1} v).obj _ ⟶ _ => z.val.app
        (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (modulePullbackPointValue v _ P
          (stackFiniteLocallyFree_toEtaleSection N (op A.object) s))) (t N).hom_inv_id

/-- The pullback to the big flat site of the small étale module of a finite locally free module `N`
has, at the point of `F` given by a point `x` of the extension, the sections of `N` over `x`. This is
natural in `x` and in `N`, and compatible with multiplication by functions. -/
theorem exists_flatPullback_sections (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v) :
    ∃ c : ∀ N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
            ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).obj
              ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
                  (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
                    (stackFiniteLocallyFree_toEtale N)))).obj,
      (∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier),
        Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val)
            AddCommGrpCat.uliftFunctor.{1} ≫ (c N').hom =
          (c N).hom ≫ Functor.whiskerLeft (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op
            ((SheafOfModules.toSheaf (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}))).map
              ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                site.structureSheafAsSmall.{0, 1, 1} v).map ((SheafOfModules.restrictScalars
                  (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
                    (stackFiniteLocallyFree_toEtaleMap δ)))).hom) ∧
      ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (x : (sliceExtension F).CoGrothendieck)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
                x)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
        (a : Scheme.Γ.obj (op x.base)) (m : N.carrier.val.obj (op x)),
        (c N).hom.app (op x) (ULift.up ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
            (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x) from a) • m)) =
          (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
              (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
                x)) from
            (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _)
              (ULift.up a)) •
            (show ((Sheaf.modulePullback (structureSheafCommRing (sliceExtension F))
                site.structureSheafAsSmall.{0, 1, 1} v).obj ((SheafOfModules.restrictScalars
                  (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
                    (stackFiniteLocallyFree_toEtale N))).val.obj (op ((sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj
                x)) from
              (c N).hom.app (op x) (ULift.up m)) := by
  obtain ⟨d, hd, -⟩ :=
    exists_setComparison_functions_chartSliceData F hF hStk site hDM v hv
  obtain ⟨c, h1, h2, -⟩ := exists_flatPullback_sections_pointValue F hF hStk site hDM v d hd
  exact ⟨c, h1, h2⟩

end HodgeAtoms.Stack
