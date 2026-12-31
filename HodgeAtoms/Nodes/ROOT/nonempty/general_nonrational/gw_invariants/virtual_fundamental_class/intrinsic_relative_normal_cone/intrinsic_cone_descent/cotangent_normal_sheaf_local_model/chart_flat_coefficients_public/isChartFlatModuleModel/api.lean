module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]


end


set_option backward.isDefEq.respectTransparency false in
/-- The defining equation of the flat module model. -/
theorem isChartFlatModuleModel_eq :
    @isChartFlatModuleModel = (by
      intro Base F hF hStk site hX S p chart N
      intro X J R O K Z qb q A real v d rEt rFl vU square eEt eFl sameScheme toFlat flat hFlat E model
      let chartSite := sliceChartFunctor hX Z.object
      let U := chart.U
      let Y := (schemeStack U).toSchPseudofunctor
      let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
      let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
      let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
      let eps := etaleZariskiRingedToposMorphism U
      let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
      let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
      let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward (down.obj q).base
      let ev := real.choose_spec.choose_spec.2.choose
      let flatEq : flat = real.choose_spec.choose.obj (sameScheme.symm ▸ N) :=
        hFlat.trans (chartTransportModuleObj sameScheme real.choose_spec.choose N)
      exact ∀ W : U.Opens,
        let B := chartSite.obj (opensSite.obj W)
        let chartW : SchemeChartEtaleObjectData X :=
          ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
        let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
        let abs := chartAbsoluteRepresentableMap A qb v.geometric d chartW
        ∃ (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
            (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
          (openImmersion : IsOpenImmersion (project.obj V).hom)
          (range : HEq (project.obj V).hom.opensRange W),
        isChartSliceRepresentableComparison Z.object q B V R O v rEt rFl vU square eEt eFl abs rel ∧
        ∀ s : N.obj.val.obj (op W),
          let x := (model.hom.app (op W)) (ULift.up s)
          let xs := (uD.hom.app E).hom.app (op (opens.functor.obj W)) x
          let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat xs
          (ev.hom.app (sameScheme.symm ▸ N)).app (op V)
            ((eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) t) =
            ULift.up (chartNativeFlatOpenSection sameScheme (project.obj V) N W openImmersion range s)) := by
  exact Eq.refl _

end HodgeAtoms.Stack
