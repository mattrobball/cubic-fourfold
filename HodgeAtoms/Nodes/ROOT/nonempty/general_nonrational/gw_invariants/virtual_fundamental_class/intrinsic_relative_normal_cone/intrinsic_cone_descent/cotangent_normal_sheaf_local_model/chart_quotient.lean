module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_dual_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_of_points
public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false in
/-- The conormal translation quotient and its flat Picard model with compatible points. -/
@[blueprint "HodgeAtoms.Stack.cotangentNormalChartQuotient"]
theorem cotangentNormalChartQuotient {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
      let O := site.structureSheafAsSmall.{0,1,1}
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      let Oq := O.over q
      let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
      let toFlat : QuasicoherentSheaf U ⥤ Flq :=
        sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
      let dFlat := toFlat.map dQC
      let dualOn := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map dFlat.op)
      let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn
      let Qchart := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
      let Q := conormalTranslationQuotient dQC
      let testChart := normalSheafChartTests F q sameScheme
      ∃ (geometricQuotient : Q.X.toSchPseudofunctor.CoGrothendieck ≌
            Qchart.CoGrothendieck)
        (pointModel : conormalQuotientPointModel (dQC)
            ((SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn)
            testChart geometricQuotient.functor),
      letI := conormalTranslationGrpObjAdapter (H : QuasicoherentSheaf U)
      letI := conormalTranslationAction dQC
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => pointModel.groupPoints.hom.app (op V) (ULift.up x)) ∧
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => pointModel.conePoints.hom.app (op V) (ULift.up x)) := by
  obtain ⟨p, eval, add, natural⟩ := chartFlatDualPoints F site q sameScheme
  intro O J Oq Flq toFlat dFlat dualOn ad Qchart Q testChart
  obtain ⟨e, m, hg, hc⟩ := conormalTranslationQuotient_of_points F site q sameScheme dQC hH
    ad (p H) (p E) (add H) (add E) (natural dQC)
  refine ⟨e, m, ?_, ?_⟩
  · rw [hg]
    exact eval H
  · rw [hc]
    exact eval E

end HodgeAtoms.Stack
