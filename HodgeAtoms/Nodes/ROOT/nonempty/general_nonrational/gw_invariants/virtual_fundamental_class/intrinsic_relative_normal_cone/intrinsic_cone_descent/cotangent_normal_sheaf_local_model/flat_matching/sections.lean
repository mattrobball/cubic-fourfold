module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatModuleModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On an open represented by a flat test, the flat normalization equation
determines a unique bijection on sections. -/
theorem existsUnique_chartFlatSectionEquiv {Base : Scheme.{0}}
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
    let real := flatSlice_vectorModuleRealization F site q
    ∀ (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    ∀ (flat : SheafOfModules.{1} (ringCatSheaf (O.over q))) (hFlat : flat = toFlat.obj N),
    let E := (normalChartSliceModules hX Z.object).obj ((Sheaf.moduleDirectImage.{1} vU).obj flat)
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
    ∀ W : U.Opens,
    let B := chartSite.obj (opensSite.obj W)
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    ∀ (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
      (openImmersion : IsOpenImmersion (project.obj V).hom)
      (range : HEq (project.obj V).hom.opensRange W),
    let eval := fun x : (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W) =>
      let xs := (uD.hom.app E).hom.app (op (opens.functor.obj W)) x
      let t := chartFlatModuleSection (R.over Z.object) (O.over q) vU B V rel flat xs
      (ev.hom.app (sameScheme.symm ▸ N)).app (op V)
        ((eqToHom (congrArg (fun M => M.val.obj (op V)) flatEq)) t)
    let native := chartNativeFlatOpenSection sameScheme (project.obj V) N W openImmersion range
    ∃! e : ULift.{1} (N.obj.val.obj (op W)) ≃
        (schemeEtaleZariskiModulePresheaf chart.U E).obj (op W),
      ∀ s, eval (e (ULift.up s)) = ULift.up (native s) := by
  have matchSections {A C : Type} {B : Type 1} (f : B → ULift.{1} C) (g : A → C)
      (hf : Function.Bijective f) (hg : Function.Bijective g) :
      ∃! e : ULift.{1} A ≃ B, ∀ s, f (e (ULift.up s)) = ULift.up (g s) := by
    let l := Equiv.ofBijective f hf
    let r := Equiv.ulift.{1}.trans ((Equiv.ofBijective g hg).trans Equiv.ulift.{1}.symm)
    refine ⟨r.trans l.symm, fun s => l.apply_symm_apply (r (ULift.up s)), ?_⟩
    intro e he
    apply Equiv.ext
    rintro ⟨s⟩
    apply hf.1
    exact (he s).trans (l.apply_symm_apply (r (ULift.up s))).symm
  intro X J R O K Z qb q real vU sameScheme toFlat flat hFlat E chartSite U Y trivialChart
    opensSite opens eps uD down project ev flatEq W B chartW V rel openImmersion range eval native
  let a := ((sheafToPresheaf _ (Type 1)).mapIso (uD.app E)).app (op (opens.functor.obj W))
  let b := Equiv.ofBijective _ (chartFlatModuleSection_bijective (R.over Z.object) (O.over q)
    vU B V rel flat)
  let c := eqToIso (congrArg (fun M => M.val.obj (op V)) flatEq)
  let d := (ev.app (sameScheme.symm ▸ N)).app (op V)
  exact matchSections eval native
    ((ConcreteCategory.bijective_of_isIso d.hom).comp
      ((ConcreteCategory.bijective_of_isIso c.hom).comp (b.bijective.comp a.toEquiv.bijective)))
    (chartNativeFlatOpenSection_bijective sameScheme (project.obj V) N W openImmersion range)

end HodgeAtoms.Stack
