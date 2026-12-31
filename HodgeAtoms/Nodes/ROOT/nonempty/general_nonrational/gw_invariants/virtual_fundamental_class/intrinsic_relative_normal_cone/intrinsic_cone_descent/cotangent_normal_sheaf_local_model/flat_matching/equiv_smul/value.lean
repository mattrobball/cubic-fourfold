module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_smul.pulled_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.equiv_smul.scalar

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Through a compatible comparison of flat tests, the scalar obtained from a function on an
open of the chart is the pullback of that function to the test. -/
theorem chartFlatOpenScalar_value {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) :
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
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison A qb v.geometric d Z)),
    let vU := dat.vA
    let U := chart.U
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let project := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    ∀ W : U.Opens,
    let B := (sliceChartFunctor hX Z.object).obj (opensSite.obj W)
    let chartW : SchemeChartEtaleObjectData X :=
      ⟨B.left, (U.restrictFunctor ⋙ Over.forget U).obj W, Iso.refl _⟩
    let V : Over q := Over.mk (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom))
    ∀ (rel : vU.geometric.L.obj ((presheafToSheaf (J.over Z.object) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj V))
      (_ : isChartSliceRepresentableComparison Z.object q B V R O v dat.rEt dat.rFl vU dat.square
        dat.eEt dat.eFl (chartAbsoluteRepresentableMap A qb v.geometric d chartW) rel)
      (a : U.ringCatSheaf.obj.obj (op W))
      (hBase : (project.obj V).left = AlgebraicGeometry.Scheme.Opens.toScheme W),
    let gFunc : globalFunctions (opensSite.obj W).V.obj :=
      (representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).symm
        (U.restrictFunctorΓ.inv.app (op W) a)
    let b : (ringCatSheaf (R.over Z.object)).obj.obj (op B) :=
      (toSheafify J (structurePresheaf X)).app (op B.left) gFunc
    let pt := rel.inv.hom.app (op V) ((toSheafify (K.over q) (yoneda.obj V)).app (op V) (𝟙 V))
    let r : (ringCatSheaf (O.over q)).obj.obj (op V) :=
      cotangentPulledBackRingSections vU.geometric vU.structureMap pt b
    (real.choose.hom.app (op V) r).down =
      (Scheme.Γ.map (eqToHom hBase).op).hom ((U.restrictFunctorΓ.inv.app (op W)).hom a) := by
  intro X J R O K Z qb q A real v d dat vU U Y trivialChart opensSite down project W B chartW V
    rel hrel a hBase gFunc b pt r
  have h1 := pulledRing_of_chartSliceComparison A qb d Z chartW dat B.hom
    (qb.map (X := chartW) (Y := Z) (InducedCategory.homMk B.hom)) rel hrel b
  exact (congrArg (fun z => (real.choose.hom.app (op V) z).down) h1).trans
    (chartFlatAbsoluteScalar_value F hF hStk site hX chart W a hBase)

end HodgeAtoms.Stack
