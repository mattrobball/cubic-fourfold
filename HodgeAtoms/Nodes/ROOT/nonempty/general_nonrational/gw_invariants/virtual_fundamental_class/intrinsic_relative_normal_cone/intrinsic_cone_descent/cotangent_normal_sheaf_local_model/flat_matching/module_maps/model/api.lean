module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.sites
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.underlying

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Base : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over Base))
  (site : @StackBigFlatSite Base F (fun T => hF (op T)))
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  {S : StackInGroupoids.{0}}
  {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  (chart : RelativeConeEmbeddingChart p)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Two normalized flat module models for the same chart and slice data commute on every open
with a morphism of quasicoherent sheaves. -/
theorem chartFlatModuleModel_map {N M : QuasicoherentSheaf chart.U} (φ : N ⟶ M)
    (dat : ChartSliceData (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      site.structureSheafAsSmall.{0,1,1} (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (normalSheafChartEtaleObject chart).object ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))
      (geometricChartComparison
        (inducedFunctor (fun a : SchemeChartEtaleObjectData
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => a.object))
        (schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck))
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX).geometric
        (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
        (normalSheafChartEtaleObject chart)))
    (sameScheme : (AsSmall.down.obj ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))).base.left = chart.U)
    (H : QuasicoherentSheaf chart.U ⥤
      SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0,1,1}.over ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart)))))
    (hH : H = (sameScheme ▸ (flatSlice_vectorModuleRealization F site ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))).choose_spec.choose :
          QuasicoherentSheaf chart.U ⥤
            SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0,1,1}.over ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))))))
    (rN : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U
        ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj
        ((Sheaf.moduleDirectImage.{1} dat.vA).obj
        (H.obj N))))
    (rM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj M.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U
        ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj
        ((Sheaf.moduleDirectImage.{1} dat.vA).obj
        (H.obj M))))
    (hN : isChartFlatModuleModel F hF hStk site hX chart N
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
      dat.rEt dat.rFl dat.vA
      dat.square dat.eEt dat.eFl sameScheme (H.obj N) (congrArg (fun G => G.obj N) hH) rN)
    (hM : isChartFlatModuleModel F hF hStk site hX chart M
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
      dat.rEt dat.rFl dat.vA
      dat.square dat.eEt dat.eFl sameScheme (H.obj M) (congrArg (fun G => G.obj M) hH) rM)
    (W : chart.U.Opens) (s : N.obj.val.obj (op W)) :
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism chart.U)).map
      ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).map
        ((Sheaf.moduleDirectImage.{1} dat.vA).map
        (H.map φ)))).val.app
        (op (AsSmall.equiv.functor.obj W)) (rN.hom.app (op W) (ULift.up s)) =
      rM.hom.app (op W) (ULift.up (φ.hom.val.app (op W) s)) := by
  refine (hN W).elim fun rel h₁ => h₁.elim fun o h₂ => h₂.elim fun range h => ?_
  refine (hM W).elim fun rel' h₁' => h₁'.elim fun o' h₂' => h₂'.elim fun range' h' => ?_
  have hrel : rel = rel' := chartFlatComparison_unique h.1 h'.1 (dat.tFl ≫ dat.eFl.hom.app _)
    (fun A x => dat.hTautFl A x)
  have mid := chartFlatTransport_map_of_sites hH φ hrel h.2 h'.2 s
  have mid' := map_eq_of_eq mid
    (rN.hom.app (op W) (ULift.up s)) (rM.hom.app (op W) (ULift.up (φ.hom.val.app (op W) s)))
    (eqToIso_sheaf_apply HEq.rfl) (eqToIso_sheaf_apply HEq.rfl)
  exact eq_of_chartSlice_map (S := S) (p := p) hX chart
    ((Sheaf.moduleDirectImage.{1} dat.vA).map (H.map φ)) W _ _ mid'

end HodgeAtoms.Stack
