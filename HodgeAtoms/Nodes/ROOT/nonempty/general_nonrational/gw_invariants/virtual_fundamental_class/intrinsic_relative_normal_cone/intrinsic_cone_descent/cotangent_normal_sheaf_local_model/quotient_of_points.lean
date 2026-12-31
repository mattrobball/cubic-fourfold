module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport_public.normalChartScalarCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_of_points_model.conormal_points_comparison

public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false in
/-- Taking torsor sections compares translation and abelian quotients for prescribed
additive identifications of the two point sheaves. -/
@[blueprint "HodgeAtoms.Stack.conormalTranslationQuotient_of_points"]
theorem conormalTranslationQuotient_of_points {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (dQC : E ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) :
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      let tests := normalSheafChartTests F q sameScheme
      let spec := relativeSpecSymmetricAlgebraAddGrp U
      let Q := conormalTranslationQuotient dQC
      ∀ (ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1}))
        (pH : tests.op ⋙ yoneda.obj (spec.obj (op H)).X ⋙ uliftFunctor.{1,0} ≅
          ad.left.obj ⋙ forget AddCommGrpCat)
        (pE : tests.op ⋙ yoneda.obj (spec.obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
          ad.right.obj ⋙ forget AddCommGrpCat),
        (∀ V (x y : tests.obj V ⟶ (spec.obj (op H)).X),
          letI := conormalTranslationGrpObjAdapter H
          pH.hom.app (op V) (ULift.up (x * y)) =
            pH.hom.app (op V) (ULift.up x) + pH.hom.app (op V) (ULift.up y)) →
        (∀ V (x y : tests.obj V ⟶ (spec.obj (op E)).X),
          letI := conormalTranslationGrpObjAdapter E
          pE.hom.app (op V) (ULift.up (x * y)) =
            pE.hom.app (op V) (ULift.up x) + pE.hom.app (op V) (ULift.up y)) →
        (∀ V (v : tests.obj V ⟶ (spec.obj (op H)).X),
          ad.hom.hom.app (op V) (pH.hom.app (op V) (ULift.up v)) =
            pE.hom.app (op V) (ULift.up (v ≫ (spec.map dQC.op).hom.hom))) →
        ∃ (e : Q.X.toSchPseudofunctor.CoGrothendieck ≌
            (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck)
          (m : conormalQuotientPointModel dQC ad tests e.functor),
          letI := conormalTranslationGrpObjAdapter H
          letI := conormalTranslationAction dQC
          m.groupPoints = pH ∧ m.conePoints = pE := by
  exact conormalTranslationQuotient_of_points_comparison F site q sameScheme dQC hH

end HodgeAtoms.Stack
