module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.chart_slice_lift_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_chart_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.flat_ring_value

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))
  (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
    site.structureSheafAsSmall.{0, 1, 1})
  {W : Scheme.{0}} (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
  (hwW : IsRepresentableWith (HoldsViaSome @Etale) wW)

/-- If the images of the charts of the opens of a scheme chart W in the slice of the big flat site
over a point of W are identified with those opens, compatibly with restriction and with functions,
then the Zariski lift of a quasi-coherent sheaf on W is the direct image of the étale module on W that
its flat realization induces. -/
theorem nonempty_zariskiLift_iso_flatSlice_of_arrows (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p : SchemeCharts(X) ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let q : SchemeCharts(X) ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let Z : SchemeCharts(X) := schemeChart wW hwW
    let Y₀ : F.CoGrothendieck := ⟨Over.mk cW, yW⟩
    let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj Y₀
    let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
      R T v.structureMap
    ∀ (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (γ : (schemeChartToBigFlat F).obj Z ⟶ Y₀),
      let Q' := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F
      let pY : Over Y ⥤ Over W := Over.post Q' ⋙ Over.iteratedSliceForward (Q'.obj Y)
      let B' : ∀ _ : W.Opens, Over Y := fun U => (Over.map (AsSmall.up.map γ : q.obj Z ⟶ Y)).obj
        (Over.mk (q.map (opensChartsArrow hDM wW hwW U)))
      ∀ (ε : ∀ U : W.Opens, Over.mk U.ι ≅ pY.obj (B' U))
        (_ : ∀ {U V : W.Opens} (i : U ⟶ V)
          (kq : Over.mk (q.map (opensChartsArrow hDM wW hwW U)) ⟶
            Over.mk (q.map (opensChartsArrow hDM wW hwW V)))
          (_ : kq.left = q.map ((opensCharts hDM wW hwW).map i)),
          (Over.homMk (W.homOfLE i.le) (by simp) : Over.mk U.ι ⟶ Over.mk V.ι) ≫ (ε V).hom =
            (ε U).hom ≫ pY.map ((Over.map (AsSmall.up.map γ : q.obj Z ⟶ Y)).map kq))
        (_ : ∀ (U : W.Opens) (r : Γ(W, U)),
        (Scheme.bigRingCatSheaf W).obj.map (ε U).hom.op
          ((flatSlice_vectorModuleRealizationBundle F site Y).ringIso.hom.app (op (B' U))
            (show (ringCatSheaf (T.over Y)).obj.obj (op (B' U)) from
              (d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app
                (op ((opensCharts hDM wW hwW).obj U))
                (β.hom.app (op ((opensCharts hDM wW hwW).obj U).object)
                  ((toSheafify J (structurePresheaf X)).app
                    (op ((opensCharts hDM wW hwW).obj U).object)
                    ((representedGlobalSectionsEvaluation U.toScheme).symm
                      (W.restrictFunctorΓ.inv.app (op U) r)))))).down =
          (U.ι.appLE U ⊤ (by simp)).hom r),
      ∀ dat : ChartSliceData R T v (p.obj Z) (q.obj Z)
          (geometricChartComparison p q v.geometric d Z),
        Nonempty ((SheafOfModules.isQuasicoherent W.ringCatSheaf).ι ⋙ nativeZariskiModuleLift W ≅
          (((flatSlice_vectorModuleRealizationBundle F site Y).functor ⋙
              SheafOfModules.overMap (ringCatSheaf T) (AsSmall.up.map γ : q.obj Z ⟶ Y)) ⋙
            Sheaf.moduleDirectImage dat.vA ⋙ normalChartSliceModules hDM (p.obj Z)) ⋙
              Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)) := by
  intro X J R T K p q Z Y₀ Y β d γ Q' pY B' ε hεres hring dat
  have : ∀ T' : Over S, IsGroupoid (F.obj ⟨op T'⟩) := fun T' => hF _
  obtain ⟨e, henat, heres, hesmul⟩ := exists_flatSlice_opensSections F site Y
  let m : QuasicoherentSheaf W ⥤ W.Modules := (SheafOfModules.isQuasicoherent W.ringCatSheaf).ι
  have H := nonempty_zariskiLift_iso_chartSlice_family hDM v q d wW hwW m
    (AsSmall.up.map γ : q.obj Z ⟶ Y) (flatSlice_vectorModuleRealizationBundle F site Y).functor dat
    pY (fun {U B} ε a r => (Scheme.bigRingCatSheaf W).obj.map ε.hom.op
      ((flatSlice_vectorModuleRealizationBundle F site Y).ringIso.hom.app (op B) a).down =
        (U.ι.appLE U ⊤ (by simp)).hom r) e henat heres hesmul ε hεres hring
  exact H

/-- The Zariski lift of a quasi-coherent sheaf on a scheme chart W is the direct image of the étale
module on W that its flat realization induces, for some comparison of the chart with the given point
of the big flat site. -/
theorem exists_zariskiLift_iso_flatSlice (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW)) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p : SchemeCharts(X) ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let q : SchemeCharts(X) ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let Z : SchemeCharts(X) := schemeChart wW hwW
    let Y₀ : F.CoGrothendieck := ⟨Over.mk cW, yW⟩
    let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj Y₀
    let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
      R T v.structureMap
    ∀ (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (_ : ∀ (A : SchemeCharts(X)), ∃ hΓ : T.obj.obj (op (q.obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
        ∀ s : globalFunctions A.object.V.obj,
          (eqToHom hΓ).hom ((d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app (op A)
            (β.hom.app (op A.object) ((toSheafify J (structurePresheaf X)).app (op A.object) s))) =
          ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
            (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))),
      ∃ γ : (schemeChartToBigFlat F).obj Z ≅ Y₀,
      ∀ dat : ChartSliceData R T v (p.obj Z) (q.obj Z)
          (geometricChartComparison p q v.geometric d Z),
        Nonempty ((SheafOfModules.isQuasicoherent W.ringCatSheaf).ι ⋙ nativeZariskiModuleLift W ≅
          (((flatSlice_vectorModuleRealizationBundle F site Y).functor ⋙
              SheafOfModules.overMap (ringCatSheaf T) (AsSmall.up.map γ.hom : q.obj Z ⟶ Y)) ⋙
            Sheaf.moduleDirectImage dat.vA ⋙ normalChartSliceModules hDM (p.obj Z)) ⋙
              Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)) := by
  intro X J R T K p q Z Y₀ Y β d hd
  obtain ⟨γ, h, hι, hres⟩ := exists_opensPoints F hF hStk hDM wW hwW cW yW hyW
  obtain ⟨ε, hε, hεres⟩ := exists_opensChart_arrows F hF hStk hDM wW hwW cW yW γ.hom h hι hres
  exact ⟨γ, nonempty_zariskiLift_iso_flatSlice_of_arrows F hF hStk site hDM v wW hwW cW yW d γ.hom ε
    hεres (fun U r => flatSlice_ringIso_chartValue F hF hStk site hDM v wW hwW cW yW d hd γ.hom h U
      (ε U).hom (hε U) r)⟩

end HodgeAtoms.Stack
