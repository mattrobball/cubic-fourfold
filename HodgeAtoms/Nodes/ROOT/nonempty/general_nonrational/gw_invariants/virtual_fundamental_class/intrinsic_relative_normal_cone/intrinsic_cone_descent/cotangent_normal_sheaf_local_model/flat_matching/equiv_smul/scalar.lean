module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chosen_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.base_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The absolute comparison of étale and flat tests carries the sheafified value of a function
on an open of the chart to the pullback of that function to the flat test. -/
theorem chartFlatAbsoluteScalar_value
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (W : chart.U.Opens) (a : chart.U.ringCatSheaf.obj.obj (op W)) :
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
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let B := (sliceChartFunctor hX Z.object).obj (opensSite.obj W)
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    let gFunc : globalFunctions (opensSite.obj W).V.obj :=
      (representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).symm (U.restrictFunctorΓ.inv.app (op W) a)
    let bSlice : R.obj.obj (op chartW.object) :=
      (toSheafify J (structurePresheaf X)).app (op B.left) gFunc
    let bAbs : (ringCatSheaf (O.over q)).obj.obj (op V) :=
      (d.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj O)).app (op chartW)
        ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
          R O v.structureMap).hom.app (op chartW.object)).hom bSlice)
    ∀ hBaseW : (project.obj V).left = (AlgebraicGeometry.Scheme.Opens.toScheme W),
    (real.choose.hom.app (op V) bAbs).down =
      (Scheme.Γ.map (eqToHom hBaseW).op).hom ((U.restrictFunctorΓ.inv.app (op W)).hom a) := by
  have eqToHom_ulift_scheme :
      ∀ {R' : CommRingCat.{1}} {S₁ S₂ : Scheme.{0}}
        (hS : S₁ = S₂)
        (hΓ : R' = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op S₂))))
        (s : R') (t : Scheme.Γ.obj (op S₂)),
        (eqToHom hΓ).hom s = ULift.up t →
        (eqToHom (hΓ.trans (congrArg (fun S : Scheme.{0} =>
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op S)))) hS.symm))).hom s =
          ULift.up ((Scheme.Γ.map (eqToHom hS).op).hom t) := by
    intro R' S₁ S₂ hS hΓ s t hs
    subst hS
    exact hs
  intro X J R O K Z qb q A real v d U Y trivialChart opensSite down project B chartW V gFunc
    bSlice bAbs hBaseW
  let spec := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose_spec
  have hspec1 := spec.choose_spec.1
  obtain ⟨hΓ, hval⟩ := hspec1.1 chartW
  have hcompat := hspec1.2 O chartW
    ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
      R O v.structureMap).hom.app (op chartW.object)).hom bSlice)
  have hval' : (eqToHom hΓ).hom bAbs =
      ULift.up ((U.restrictFunctorΓ.inv.app (op W)).hom a) :=
    (congrArg (eqToHom hΓ).hom hcompat.symm).trans
      ((hval gFunc).trans (congrArg ULift.up
        ((representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).apply_symm_apply _)))
  have hΓ' := hΓ.trans (congrArg (fun S : Scheme.{0} =>
    CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op S)))) hBaseW.symm)
  have hval'' := eqToHom_ulift_scheme hBaseW hΓ bAbs
    ((U.restrictFunctorΓ.inv.app (op W)).hom a) hval'
  have : ∀ T' : Over Base, IsGroupoid (F.obj ⟨op T'⟩) := fun T' => hF _
  exact flatSlice_chosen_ringIso_value F site q V _ hΓ' bAbs hval''

/-- The flat test of an open of the chart is the open itself with its inclusion, up to the
identifications of the underlying schemes. -/
theorem chartFlatOpen_base
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (sameScheme : (AsSmall.down.obj ((schemeChartToBigFlat F ⋙
      (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
        (normalSheafChartEtaleObject chart))).base.left = chart.U)
    (W : chart.U.Opens) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let B := (sliceChartFunctor hX Z.object).obj (opensSite.obj W)
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    ∃ hBaseW : (project.obj V).left = (AlgebraicGeometry.Scheme.Opens.toScheme W),
      (project.obj V).hom = eqToHom hBaseW ≫ W.ι ≫ eqToHom sameScheme.symm := by
  intro X Z qb q U Y trivialChart opensSite down project B chartW V
  obtain ⟨eBase, heBase⟩ := schemeChartToBigFlat_base_map F
  refine ⟨eBase chartW, ?_⟩
  let k := InducedCategory.homMk (F := SchemeChartEtaleObjectData.object)
    (X := chartW) (Y := Z) B.hom
  refine (heBase k).trans ?_
  have hφ : B.hom.φ = AlgSpace.ofScheme.map W.ι := by
    ext T t
    change (t ≫ W.ι) ≫ 𝟙 U = t ≫ W.ι
    exact Category.comp_id _
  change _ ≫ AlgSpace.ofScheme.preimage (𝟙 _ ≫ B.hom.φ ≫ 𝟙 _) ≫ _ = _
  have h : AlgSpace.ofScheme.preimage (𝟙 _ ≫ B.hom.φ ≫ 𝟙 _) = W.ι :=
    (congrArg AlgSpace.ofScheme.preimage
      ((Category.id_comp _).trans ((Category.comp_id _).trans hφ))).trans
        (AlgSpace.ofScheme.preimage_map W.ι)
  exact congrArg (fun z => eqToHom _ ≫ z ≫ eqToHom _) h

end HodgeAtoms.Stack
