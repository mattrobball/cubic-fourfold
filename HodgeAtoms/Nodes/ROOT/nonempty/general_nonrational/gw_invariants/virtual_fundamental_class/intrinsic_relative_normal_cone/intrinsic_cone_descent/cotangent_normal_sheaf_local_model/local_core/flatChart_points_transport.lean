module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The points of two point models that are equal over equal objects of a site. -/
theorem pointModel_points_heq {U : Scheme.{0}} {C : Type 1} [Category.{1} C]
    {J : GrothendieckTopology C} {q q' : C} (h : q = q')
    {M M' G G' : QuasicoherentSheaf U} (hM : M = M') (hG : G = G')
    {d : M ⟶ G} {d' : M' ⟶ G'} (hd : HEq d d')
    {ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1})}
    {ad' : Arrow (Sheaf (J.over q') AddCommGrpCat.{1})} (had : HEq ad ad')
    {tests : Over q ⥤ Over U} {tests' : Over q' ⥤ Over U} (ht : HEq tests tests')
    {E : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (J.over q) ad.left ad.right ad.hom).CoGrothendieck}
    {E' : (conormalTranslationQuotient d').X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (J.over q') ad'.left ad'.right ad'.hom).CoGrothendieck}
    (hE : HEq E E')
    {pm : conormalQuotientPointModel d ad tests E.functor}
    {pm' : conormalQuotientPointModel d' ad' tests' E'.functor} (hpm : HEq pm pm') :
    (
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      letI := conormalTranslationGrpObjAdapter G'
      letI := conormalTranslationAction d'
      HEq
        (fun (V : Over q) (x : tests.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X) =>
          pm.groupPoints.hom.app (op V) (ULift.up x))
        (fun (V : Over q') (x : tests'.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G')).X) =>
          pm'.groupPoints.hom.app (op V) (ULift.up x))) ∧
    (
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      letI := conormalTranslationGrpObjAdapter G'
      letI := conormalTranslationAction d'
      HEq
        (fun (V : Over q) (x : tests.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X) =>
          pm.conePoints.hom.app (op V) (ULift.up x))
        (fun (V : Over q') (x : tests'.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M')).X) =>
          pm'.conePoints.hom.app (op V) (ULift.up x))) := by
  subst h
  subst hM
  subst hG
  cases hd
  cases had
  cases ht
  cases hE
  cases hpm
  exact ⟨HEq.rfl, HEq.rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Points read as functionals on the dual, at two equal objects of the site. -/
theorem isChartFlatDualPointIdentification_transport {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {q q' : AsSmall.{1} F.CoGrothendieck} (h : q = q')
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = U)
    {M M' : QuasicoherentSheaf U} (hM : M = M') :
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let toFlat' : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hq' ▸ (flatSlice_vectorModuleRealization F site q').choose_spec.choose
    ∀ {i : letI := TauCeti.SheafOfModules.monoidalClosed (O.over q)
          ∀ V : Over q, ((normalSheafChartTests F q hq).obj V ⟶
            ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X) →
          (SheafOfModules.dual (toFlat.obj M)).val.obj (op V)}
      {i' : letI := TauCeti.SheafOfModules.monoidalClosed (O.over q')
          ∀ V : Over q', ((normalSheafChartTests F q' hq').obj V ⟶
            ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M')).X) →
          (SheafOfModules.dual (toFlat'.obj M')).val.obj (op V)},
      HEq i i' → isChartFlatDualPointIdentification F site q hq M i →
        isChartFlatDualPointIdentification F site q' hq' M' i' := by
  subst h
  obtain rfl : hq = hq' := rfl
  subst hM
  refine fun hi => ?_
  cases hi
  with_reducible exact id

end HodgeAtoms.Stack.CotangentLocal
