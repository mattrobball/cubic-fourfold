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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_global_functions

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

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

/-- The function on an open of W, read as a section of the structure sheaf of the big flat site over
the chart of that open, is carried by the ring comparison of the slice to that function. -/
theorem flatSlice_ringIso_chartValue (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩) :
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
            (A.chart.inv.hom.app (op A.U) (𝟙 A.U)))))
      (γ : (schemeChartToBigFlat F).obj Z ⟶ Y₀)
      (h : ∀ B : SchemeCharts(X), (totalProj F).obj ((schemeChartToBigFlat F).obj B) = B.U),
      let Q' := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F
      let pY : Over Y ⥤ Over W := Over.post Q' ⋙ Over.iteratedSliceForward (Q'.obj Y)
      let B' : ∀ _ : W.Opens, Over Y := fun U => (Over.map (AsSmall.up.map γ : q.obj Z ⟶ Y)).obj
        (Over.mk (q.map (opensChartsArrow hDM wW hwW U)))
      ∀ (U : W.Opens) (ε : Over.mk U.ι ⟶ pY.obj (B' U))
        (_ : ε.left = eqToHom (h ((opensCharts hDM wW hwW).obj U)).symm) (r : Γ(W, U)),
        (Scheme.bigRingCatSheaf W).obj.map ε.op
          ((flatSlice_vectorModuleRealizationBundle F site Y).ringIso.hom.app (op (B' U))
            (show (ringCatSheaf (T.over Y)).obj.obj (op (B' U)) from
              (d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app
                (op ((opensCharts hDM wW hwW).obj U))
                (β.hom.app (op ((opensCharts hDM wW hwW).obj U).object)
                  ((toSheafify J (structurePresheaf X)).app
                    (op ((opensCharts hDM wW hwW).obj U).object)
                    ((representedGlobalSectionsEvaluation U.toScheme).symm
                      (W.restrictFunctorΓ.inv.app (op U) r)))))).down =
          (U.ι.appLE U ⊤ (by simp)).hom r := by
  intro X J R T K p q Z Y₀ Y β d hd γ h Q' pY B' U ε hε r
  have : ∀ T' : Over S, IsGroupoid (F.obj ⟨op T'⟩) := fun T' => hF _
  obtain ⟨hΓ, hval⟩ := hd ((opensCharts hDM wW hwW).obj U)
  refine (flatSlice_ringIso_value F site Y (B' U) (Over.mk U.ι) ε
    (h ((opensCharts hDM wW hwW).obj U)).symm hε
    ((W.restrictFunctorΓ.inv.app (op U)).hom r) hΓ _ ?_).trans ?_
  · refine (hval _).trans (congrArg ULift.up ?_)
    exact (representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply _
  · exact restrictFunctorΓ_inv_app_apply U _ r

end HodgeAtoms.Stack
