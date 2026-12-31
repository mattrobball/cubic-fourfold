module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_application
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.change_middle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_normalized
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1

open CategoryTheory.Pretriangulated

local notation "Ringed" a:arg => SimplicialSpaceEtaleSite.ringedToposMorphism a
  (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency true in
/-- The descended immersion data over a chart: a ring map on the total
site compatible with the ambient square, with the normalized immersion
arrow identified with its direct image. -/
theorem chartImmersion_descended_data_aux
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (_I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locU : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
  let sU := (schemeStack chart.U).toSchPseudofunctor
  let sP := (schemeStack chart.P).toSchPseudofunctor
  let sS := S.toSchPseudofunctor
  let idU : sU ⟶ sU := 𝟙 _
  let idP : sP ⟶ sP := 𝟙 _
  let idS : sS ⟶ sS := 𝟙 _
  let hIdU := stackIdentity_isRepresentable (schemeStack chart.U)
  let hIdP := stackIdentity_isRepresentable (schemeStack chart.P)
  let hIdS := stackIdentity_isRepresentable S
  let sqCell : schemeStackMap chart.i ≫ chart.toTarget ≅
      chart.toSource.vcomp p ≫ idS :=
    chart.overTarget ≪≫ (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm
  ∀ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (hBase : B.base = P.base)
      (Pmap : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i) idS sqCell),
    Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase) →
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map).symm
    HEq Pmap.baseComm ep →
    ∀ (hcart : IsTwoCartesian (A := schemeStack B.source.U) (B := schemeStack chart.U) (C := schemeStack P.source.U) (D := schemeStack chart.P) B.source.map (schemeStackMap Pmap.sourceMap) (schemeStackMap chart.i) P.source.map),
    let J : RelativeDmCotangentPresentation (schemeStackMap chart.i) :=
      ⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm,
        etaleCover_of_isTwoCartesian (X := schemeStack chart.U) (P := chart.P)
          (U := P.source.U) (V := B.source.U) (schemeStackMap chart.i) P.source.map
          B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart⟩
    let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).trans
      (Bicategory.leftUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).symm
    let cellS := (Bicategory.rightUnitor (a := sS) (b := sS) idS).trans
      (Bicategory.leftUnitor (a := sS) (b := sS) idS).symm
    let cellP := (Bicategory.rightUnitor (a := sP) (b := sS) chart.toTarget).trans
      (Bicategory.leftUnitor (a := sP) (b := sS) chart.toTarget).symm
    let cellB := (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).trans
      (Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm
    let pCech := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
      idP idU hIdP hIdU (schemeStackMap chart.i) (schemeStackMap chart.i) cellI
      P.source B.source Pmap.sourceMap Pmap.sourceComm
    let qCech := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      idS idS cellS P.base B.base Pmap.baseMap Pmap.baseComm
    let dP := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idP hIdS hIdP
      chart.toTarget chart.toTarget cellP P.base P.source P.chartMap P.chartComm
    let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS idU hIdS hIdU
      (chart.toSource.vcomp p) (chart.toSource.vcomp p) cellB B.base B.source B.chartMap B.chartComm
    let ε := relativeCotangentAugmentation hU.isAlgebraicStack idU hIdU B.source hU
    let H := Pmap.totalSquares hP hU hS hS
    let m := Sheaf.RingedToposMorphism.squareBaseRingMap (Ringed dP) (Ringed dB)
      (Ringed qCech) (Ringed pCech) H.1.choose_spec.choose
    let b := (Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)) ≪≫ chart.overTarget.symm
    letI := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
    ∃ (z : (Sheaf.ringedInverseImage (Ringed dB).geometric).obj
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech S hS B.base)) ⟶
        (Sheaf.ringedInverseImage (Ringed pCech).geometric).obj
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech (schemeStack chart.P) hP.isAlgebraicStack P.source)))
      (hz : z ≫ (Ringed pCech).structureMap = (Ringed dB).structureMap),
      m.val ≫ z = (Sheaf.ringedInverseImage (Ringed pCech).geometric).map (Ringed dP).structureMap ∧
      HEq ((dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app (B.cotangentObject hU hS) ≫
        (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack (chart.toSource.vcomp p) (schemeStackMap chart.i) idU chart.toTarget b B J).val)
          ((unboundedTotalDirectImage ε).map
            (cotangentIdentityChange (Ringed dB).structureMap (Ringed pCech).structureMap z hz)) := by
  refine fun B hBase Pmap hb he hcart => ?_
  have cov := etaleCover_of_isTwoCartesian (X := schemeStack chart.U) (P := chart.P)
    (U := P.source.U) (V := B.source.U) (schemeStackMap chart.i) P.source.map B.source.map
    (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart
  have answer := chartImmersion_descended (X := schemeStack chart.P) (X' := schemeStack chart.U)
      (f := chart.toTarget) (f' := chart.toSource.vcomp p) hP hU hS P (schemeStackMap chart.i)
      chart.overTarget B Pmap hBase hb cov he
  dsimp only at answer ⊢
  exact answer

end HodgeAtoms.Stack
