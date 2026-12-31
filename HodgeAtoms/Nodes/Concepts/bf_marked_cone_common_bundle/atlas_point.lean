module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.quotient_point
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.roof_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
/-- Transport an atlas point through the quotient identification. Its
image is represented by a flat dual section on an isomorphic test. -/
theorem markedAtlasPoint {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    {I V : QuasicoherentSheaf U} (d : I ⟶ V) (A : StackOver U)
    (a : A = conormalTranslationQuotient d)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      A.X.toSchPseudofunctor)
    (h : isConormalQuotientAtlasAlong d (conormalTranslationQuotient d) (a ▸ atlas)
      (𝟙 (StackOver.toOver (conormalTranslationQuotient d)))) :
    let J := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over q
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let tests := normalSheafChartTests F q hq
    let ad := (SheafOfModules.toSheaf (ringCatSheaf R)).mapArrow.obj
      (Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ _)).map (toFlat.map d).op))
    ∀ [HasSheafify J AddCommGrpCat.{1}]
      (Q : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
        (abelianQuotientStack J ad.left ad.right ad.hom).CoGrothendieck)
      (m : conormalQuotientPointModel d ad tests Q),
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    isChartFlatDualPointIdentification F site q hq I
      (fun W x => m.conePoints.hom.app (op W) (ULift.up x)) →
    ∀ (T : Over U) (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X),
    let Q' := (a ▸ Q : A.X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J ad.left ad.right ad.hom).CoGrothendieck)
    let z := Q'.obj ⟨T.left, (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩
    ∃ (i : tests.obj z.base ≅ T) (ξ : (SheafOfModules.dual (toFlat.obj I)).val.obj (op z.base)),
      isChartFlatDualPoint F site q hq I z.base (i.hom ≫ x) ξ ∧
      quotientObjectClass z.base
          (show sliceQuotientObjects J ad.left ad.right ad.hom z.base from z.fiber) =
        (cokernel.π ad.hom).hom.app (op z.base) ξ := by
  subst A
  intro J R toFlat tests ad _ Q m
  let := conormalTranslationGrpObjAdapter V
  let := conormalTranslationAction d
  intro hm T x Q' z
  obtain ⟨i, hi⟩ := markedQuotientPoint m h T x
  exact ⟨i, _, isChartFlatDualPointIdentification.apply F site q hq I _ hm z.base (i.hom ≫ x), hi⟩

end HodgeAtoms.Stack
