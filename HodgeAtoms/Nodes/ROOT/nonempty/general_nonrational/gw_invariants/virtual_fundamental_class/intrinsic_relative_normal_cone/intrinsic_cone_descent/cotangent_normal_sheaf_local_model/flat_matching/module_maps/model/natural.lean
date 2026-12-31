module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.module_maps.model.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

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
/-- A family of normalized flat module models is natural in the quasicoherent sheaf, for any
functor equal to the chosen realization on the flat slice. -/
theorem chartFlatModuleModel_natural_of_eq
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
    (r : ∀ N : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U ((H ⋙ Sheaf.moduleDirectImage.{1} dat.vA ⋙
      normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj N))
    (hr : ∀ N, isChartFlatModuleModel F hF hStk site hX chart N
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
      dat.rEt dat.rFl dat.vA
      dat.square dat.eEt dat.eFl sameScheme (H.obj N) (congrArg (fun G => G.obj N) hH) (r N)) :
    IsNaturalZariskiModel chart.U (H ⋙ Sheaf.moduleDirectImage.{1} dat.vA ⋙
      normalChartSliceModules hX (normalSheafChartEtaleObject chart).object) r :=
  ⟨fun {N M} φ W s => chartFlatModuleModel_map F hF hStk site hX chart φ dat sameScheme H hH
    (r N) (r M) (hr N) (hr M) W s⟩

end HodgeAtoms.Stack.CotangentLocal
