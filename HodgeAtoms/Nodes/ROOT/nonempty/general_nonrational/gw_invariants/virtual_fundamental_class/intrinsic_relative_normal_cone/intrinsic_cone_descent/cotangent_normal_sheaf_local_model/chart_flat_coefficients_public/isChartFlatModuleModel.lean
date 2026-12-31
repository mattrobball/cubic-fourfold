module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartAbsoluteRepresentableMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartTransportModuleObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.PicardGroup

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
/-- The Zariski coefficient model of the direct image from the flat slice is
determined by the scheme module realization and the comparison of represented
open tests induced by the given site square. -/
def isChartFlatModuleModel {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (N : QuasicoherentSheaf chart.U) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let real := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (_d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (_square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (_eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
      (_eFl : rFl.geometric.L ≅ K.overPullback (Type 1) q)
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))), flat = toFlat.obj N →
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
    ∀ (_ : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf chart.U E), Prop := by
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
        ULift.up (chartNativeFlatOpenSection sameScheme (project.obj V) N W openImmersion range s)




end HodgeAtoms.Stack
