module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.big_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.etale_point_sections

/-!
# Sections of the étale module of a vector bundle and of its big flat module on a scheme chart

Let `N` be a finite locally free module on the extension of a stack `F` over a base scheme. On an
étale scheme chart, the sections of the small étale module of `N` are the sections of the big flat
module of `N` at the point of `F` given by the chart: both are the sections of `N` at the
tautological point of the chart.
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

/-- The point of `F` given by a scheme chart is the image of the tautological point of the
chart. -/
theorem schemeChartToBigFlat_obj_point
    (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) :
    (schemeChartToBigFlat F ⋙ AsSmall.up).obj A =
      (sliceExtensionTotalComparison F ⋙ AsSmall.up).obj
        (etaleElemToCoGroth (Y := (StackOver.ofSlice F hF hStk).X) A.object
          chartPt(A)) := rfl

/-- The sections of the étale module of `N` on a chart are the sections of the big flat module of
`N` at the point given by the chart, compatibly with restriction, maps of modules and scalars; and
a frame of `N` on the chart gives a basis of the big flat module over every object above the
point. The section given by a section of `N` over the chart is its value at the chart. -/
theorem exists_flatModule_pointSections_value :
    ∃ e : ∀ (N : SheafOfModules.{0} (ringCatSheaf (StackBigFlatSite.structureSheaf
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
          (StackOver.ofSlice F hF hStk).X.isGroupoid))) (x : (sliceExtension F).CoGrothendieck),
        N.val.obj (op x) ≃+ (bigFlatModule F hF hStk site N).val.obj
          (op ((sliceExtensionTotalComparison F ⋙ AsSmall.up).obj x)),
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
    ∃ β : ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
        ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object) ≃+
          (bigFlatModule F hF hStk site N.carrier).val.obj
            (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)),
      (∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object)),
        β N A (stackFiniteLocallyFree_toEtaleSection N (op A.object) s) =
          e N.carrier (etaleElemToCoGroth (Y := (StackOver.ofSlice F hF hStk).X) A.object
            chartPt(A)) (s.1 chartPt(A))) ∧
      (∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        {A B : InducedCategory
          (AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor =>
            A.object)} (f : A ⟶ B)
        (m : ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op B.object)),
        β N A (((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.map f.hom.op m) =
          (bigFlatModule F hF hStk site N.carrier).val.map
            ((schemeChartToBigFlat F ⋙ AsSmall.up).map f).op (β N B m)) ∧
      (∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        (m : ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object)),
        β N' A (((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ)).val.app (op A.object) m) =
          (bigFlatModuleMap F hF hStk site δ).val.app
            (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (β N A m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))))
        (r : globalFunctions A.object.V.obj)
        (m : ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object)),
        β N A ((show (ringCatSheaf (structureSheafCommRing
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)).obj.obj (op A.object) from
              (toSheafify (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
                (structurePresheaf (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)).app
                  (op A.object) r) • m) =
          (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
              (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) from
            (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))) ⟶ _)
              (ULift.up (r.1 chartPt(A)))) •
            β N A m) ∧
      ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (n : ℕ)
        (s : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object))
        (_ : ∀ (x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.CoGrothendieck)
          (φ : x ⟶ etaleElemToCoGroth A.object chartPt(A)),
          ∃ b : Module.Basis (Fin n)
              ((ringCatSheaf (StackBigFlatSite.structureSheaf
                (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
                (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x))
              (N.carrier.val.obj (op x)),
            ∀ k, b k = (N.carrier.val.map φ.op).hom ((s k).1 chartPt(A)))
        (Z : AsSmall.{1} F.CoGrothendieck)
        (g : Z ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A),
        ∃ b : Module.Basis (Fin n) ((ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
            (op Z)) ((bigFlatModule F hF hStk site N.carrier).val.obj (op Z)),
          ∀ k, b k = (bigFlatModule F hF hStk site N.carrier).val.map g.op
            (β N A (stackFiniteLocallyFree_toEtaleSection N (op A.object) (s k))) := by
  obtain ⟨γ, hγ, hγr, hγm, hγs⟩ :=
    exists_etaleModule_pointSections (Y := (StackOver.ofSlice F hF hStk).X)
  obtain ⟨e, her, hem, hes, heb⟩ := exists_bigFlatModule_sections F hF hStk site
  refine ⟨e, her, hem, hes, fun N A => (γ N A).trans (e N.carrier _),
    fun N A s => congrArg (e N.carrier _) (hγ N A s), ?_, ?_, ?_, ?_⟩
  · intro N A B f m
    exact (congrArg (e N.carrier _) (hγr N f m)).trans
      (her N.carrier ((schemeChartToBigFlatPrefunctor
        (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).map f) (γ N B m)).symm
  · intro N N' δ A m
    exact (congrArg (e N'.carrier _) (hγm δ A m)).trans (hem δ _ (γ N A m)).symm
  · intro N A h r m
    exact (congrArg (e N.carrier _) (hγs N A r m)).trans
      (hes N.carrier _ h (r.1 chartPt(A)) (γ N A m))
  · intro N A n s hs Z g
    obtain ⟨b, hb⟩ := heb N.carrier _ n (fun k => (s k).1 chartPt(A)) hs Z g
    refine ⟨b, fun k => (hb k).trans ?_⟩
    exact congrArg (fun z => (bigFlatModule F hF hStk site N.carrier).val.map g.op
      (e N.carrier _ z)) (hγ N A (s k)).symm

/-- The sections of the étale module of `N` on a chart are the sections of the big flat module of
`N` at the point given by the chart, compatibly with restriction, maps of modules and scalars; and
a frame of `N` on the chart gives a basis of the big flat module over every object above the
point. -/
theorem exists_flatModule_pointSections :
    ∃ β : ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
        ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object) ≃+
          (bigFlatModule F hF hStk site N.carrier).val.obj
            (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)),
      (∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        {A B : InducedCategory
          (AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor =>
            A.object)} (f : A ⟶ B)
        (m : ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op B.object)),
        β N A (((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.map f.hom.op m) =
          (bigFlatModule F hF hStk site N.carrier).val.map
            ((schemeChartToBigFlat F ⋙ AsSmall.up).map f).op (β N B m)) ∧
      (∀ {N N' : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X}
        (δ : N.carrier ⟶ N'.carrier)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        (m : ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object)),
        β N' A (((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).map
              (stackFiniteLocallyFree_toEtaleMap δ)).val.app (op A.object) m) =
          (bigFlatModuleMap F hF hStk site δ).val.app
            (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (β N A m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        (h : (site.structureSheafAsSmall.{0, 1, 1}).obj.obj
            (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))))
        (r : globalFunctions A.object.V.obj)
        (m : ((SheafOfModules.restrictScalars
            (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
              (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object)),
        β N A ((show (ringCatSheaf (structureSheafCommRing
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)).obj.obj (op A.object) from
              (toSheafify (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
                (structurePresheaf (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)).app
                  (op A.object) r) • m) =
          (show (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
              (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) from
            (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))) ⟶ _)
              (ULift.up (r.1 chartPt(A)))) •
            β N A m) ∧
      ∀ (N : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X)
        (A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (n : ℕ)
        (s : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object))
        (_ : ∀ (x : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.CoGrothendieck)
          (φ : x ⟶ etaleElemToCoGroth A.object chartPt(A)),
          ∃ b : Module.Basis (Fin n)
              ((ringCatSheaf (StackBigFlatSite.structureSheaf
                (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
                (StackOver.ofSlice F hF hStk).X.isGroupoid)).obj.obj (op x))
              (N.carrier.val.obj (op x)),
            ∀ k, b k = (N.carrier.val.map φ.op).hom ((s k).1 chartPt(A)))
        (Z : AsSmall.{1} F.CoGrothendieck)
        (g : Z ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A),
        ∃ b : Module.Basis (Fin n) ((ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
            (op Z)) ((bigFlatModule F hF hStk site N.carrier).val.obj (op Z)),
          ∀ k, b k = (bigFlatModule F hF hStk site N.carrier).val.map g.op
            (β N A (stackFiniteLocallyFree_toEtaleSection N (op A.object) (s k))) := by
  obtain ⟨-, -, -, -, β, -, h⟩ := exists_flatModule_pointSections_value F hF hStk site
  exact ⟨β, h⟩

end HodgeAtoms.Stack
