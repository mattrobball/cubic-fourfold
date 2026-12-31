module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChart_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- The flat chart map computed on the slice and on the corresponding big flat point
agrees even when the two constructions choose different proofs of quasicoherence. -/
theorem flatChart_normalizedMap_heq {Base : Scheme.{0}}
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
    (chart : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let w := (map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)
    let q := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj w
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U := w.fiber.2
    let conormal := @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)
    let Z := normalSheafChartEtaleObject chart
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hChart := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let presentation := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let chartPresentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hChart hS a
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
      (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    let q' : AsSmall.{1} F.CoGrothendieck := ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj Z
    let hq' : (AsSmall.down.obj q').base.left = chart.U :=
      (Z.toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let RU := ringCatSheaf (R.over Z.object)
    let EtU := SheafOfModules.{1} RU
    letI := derivedSheafLocallySmall RU
    let locEtU : HasDerivedCategory.{1} EtU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
    let JEt := etaleTopology X
    ∀ (hc : conormal.obj.IsQuasicoherent)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U))
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (eEt : rEt.geometric.L ≅ JEt.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ J.overPullback (Type 1) q)
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl)),
    HEq (@normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      chart presentation chartPresentation inferInstance locP Ω
      omegaModel.choose_spec.2.some
      v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose rEt rFl vU square eEt eFl sameScheme
      conormal.property hG dQC locEtU)
      (@normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      chart presentation chartPresentation inferInstance locP Ω
      omegaModel.choose_spec.2.some
      v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose rEt rFl vU square eEt eFl hq'
      hc hG dQC locEtU) := by
  intro X R O v J w q sameScheme conormal Z hP hChart RP locP presentation
    chartPresentation omegaModel Ω q' hq' RU EtU locEtU JEt hc hG dQC rEt rFl eEt eFl vU square
  exact @normalChartFlatConormalComparison_proof_heq Base F hF hStk site hDM S p hS A chart
    presentation chartPresentation locEt locP Ω omegaModel.choose_spec.2.some v
    (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose rEt rFl vU square eEt eFl
    sameScheme hq' conormal.property hc hG dQC locEtU

end HodgeAtoms.Stack.CotangentLocal
