module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlong
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.exists_normalizedChartSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDualPoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlongExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlongModel

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/- Points of a relative symmetric spectrum, read as the sections of a sheaf on a slice. -/
set_option quotPrecheck false in
local notation "Points(" F ", " W ", " q ", " hq ", " E ", " B ")" =>
  ((normalSheafChartTests (U := W) F q hq).op ⋙
      yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
    (B).obj ⋙ forget AddCommGrpCat.{1})

/- The identification of points with sections is additive. -/
set_option quotPrecheck false in
local notation "PointsAdd(" F ", " W ", " q ", " hq ", " E ", " p ")" =>
  (∀ V (x y : (normalSheafChartTests (U := W) F q hq).obj V ⟶
      ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X),
    letI := conormalTranslationGrpObjAdapter E
    (p).hom.app (op V) (ULift.up (x * y)) =
      (p).hom.app (op V) (ULift.up x) + (p).hom.app (op V) (ULift.up y))

/- The identifications of points with sections carry a map of quasi-coherent sheaves to
the given map of sheaves. -/
set_option quotPrecheck false in
local notation "PointsMap(" F ", " W ", " q ", " hq ", " d ", " ad ", " pH ", " pE ")" =>
  (∀ V (v : (normalSheafChartTests (U := W) F q hq).obj V ⟶
      ((relativeSpecSymmetricAlgebraAddGrp W).obj (op _)).X),
    (ad).hom.hom.app (op V) ((pH).hom.app (op V) (ULift.up v)) =
      (pE).hom.app (op V)
        (ULift.up (v ≫ ((relativeSpecSymmetricAlgebraAddGrp W).map (Quiver.Hom.op d)).hom.hom)))

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A chart map into the pullback of the normal stack is represented along a normalized
comparison of the dual quotient on the chart slice with the restricted global quotient,
with points of the relative spectra read as linear functionals. -/
structure ChartForwardData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X
      (twoFibreProductStack π chart.toSource))
    (n :
      letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
      let O := site.structureSheafAsSmall.{0,1,1}
      let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj ((goodTruncationArrow _).obj Krep)
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      N.toSchPseudofunctor.CoGrothendieck ⥤
        (abelianQuotientStack J t.left t.right t.hom).CoGrothendieck) : Prop where
  exists_slice :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := site.structureSheafAsSmall.{0,1,1}
    let trunc := (goodTruncationArrow _).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let P := abelianQuotientStack J t.left t.right t.hom
    let w := (map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)
    let q := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj w
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U := w.fiber.2
    let Flq := SheafOfModules.{1} (ringCatSheaf (O.over q))
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dual
    ∃ (pH : Points(F, chart.U, q, sameScheme, H, ad.left))
      (pE : Points(F, chart.U, q, sameScheme, @Scheme.Hom.conormal _ _ chart.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion), ad.right))
      (s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp P),
      isChartFlatDualPointIdentification F site q sameScheme _
        (fun V x => pH.hom.app (op V) (ULift.up x)) ∧
      isChartFlatDualPointIdentification F site q sameScheme _
        (fun V x => pE.hom.app (op V) (ULift.up x)) ∧
      PointsAdd(F, chart.U, q, sameScheme, H, pH) ∧
      PointsAdd(F, chart.U, q, sameScheme, @Scheme.Hom.conormal _ _ chart.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion), pE) ∧
      PointsMap(F, chart.U, q, sameScheme, d, ad, pH, pE) ∧
      IsNormalizedChartSlice F hF hStk site hDM hS p A a chart d Krep s ∧
      ChartForwardAlong F hF hStk P π chart.toSource d φ n ad pH pE s

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Every relative embedding chart with its ambient cotangent differential has a chart map
represented along a normalized comparison, and this map has a linear model. -/
theorem exists_chartForwardData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree chart.U H.obj)
    (hd : IsChartCotangentDifferential hS a chart H.obj d.hom)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))).objPreimage
        ((DmStackDualComplex F hF hStk site hDM (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
          (derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hDM hS))))
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := site.structureSheafAsSmall.{0,1,1}
    let trunc := (goodTruncationArrow _).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let P := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    ∀ n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck, n.IsEquivalence →
      n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ b →
    ∃ φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X
        (twoFibreProductStack π chart.toSource),
      φ.IsFiberwiseEquiv ∧
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π chart.toSource ≅
        (conormalTranslationQuotient d).toBase) ∧
      ChartForwardLinearModel F hF hStk site trunc π chart.toSource d φ n ∧
      ChartForwardData F hF hStk site hDM hS p A a chart d Krep π φ n := by
  refine fun n hn h => ?_
  obtain ⟨pH, pE, idH, idE, addH, addE, natural⟩ := @exists_chartDualPoints Base chart.U F
    (fun T => hF (op T)) site
    ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)))
    ((map chart.toSource).obj (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ :
      (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)).fiber.2 _ _ d
  obtain ⟨s, hl, hs, hnorm⟩ := exists_normalizedChartSlice F hF hStk site hDM hS p A a chart d hH
    hd Krep hRep
  obtain ⟨φ, hφ, hb, along⟩ := exists_chartForwardAlong F hF hStk site _ π chart.toSource d hH n _
    pH pE addH addE natural s hs h
  exact ⟨φ, hφ, hb, ChartForwardAlong.linearModel F hF hStk site _ π chart.toSource d φ n pH pE s
    along idH idE hl, ⟨⟨pH, pE, s, idH, idE, addH, addE, natural, hnorm, along⟩⟩⟩

end HodgeAtoms.Stack.CotangentLocal
