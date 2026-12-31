module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_dual_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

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

/-- The map of sheaves obtained from a map in three steps, read on a section. -/
theorem dualArrow_app {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {J : GrothendieckTopology D} (R : A ⥤ B) (K : Bᵒᵖ ⥤ C)
    (S : C ⥤ Sheaf J AddCommGrpCat.{1}) {X Y : A} (d : X ⟶ Y) {V : Dᵒᵖ}
    (a : ((R.op ⋙ K ⋙ S).obj (op Y)).obj.obj V) (b : ((R.op ⋙ K ⋙ S).obj (op X)).obj.obj V)
    (h : ((R.op ⋙ K ⋙ S).map d.op).hom.app V a = b) :
    (S.mapArrow.obj (Arrow.mk (K.map (R.map d).op))).hom.hom.app V a = b := h

set_option backward.isDefEq.respectTransparency false in
/-- The points of the relative spectra of the two ends of a map of quasi-coherent
sheaves are the sections of its dual on the flat slice, additively and compatibly. -/
theorem exists_chartDualPoints {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let Flq := SheafOfModules.{1} (ringCatSheaf (O.over q))
    let toFlat : QuasicoherentSheaf U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dual
    ∃ (pH : Points(F, U, q, sameScheme, H, ad.left)) (pE : Points(F, U, q, sameScheme, E, ad.right)),
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => pH.hom.app (op V) (ULift.up x)) ∧
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => pE.hom.app (op V) (ULift.up x)) ∧
      PointsAdd(F, U, q, sameScheme, H, pH) ∧ PointsAdd(F, U, q, sameScheme, E, pE) ∧
      PointsMap(F, U, q, sameScheme, d, ad, pH, pE) := by
  obtain ⟨p, eval, add, natural⟩ := chartFlatDualPoints F site q sameScheme
  intro O Flq toFlat dual ad
  exact ⟨p H, p E, eval H, eval E, add H, add E, fun V v =>
    dualArrow_app toFlat (MonoidalClosed.internalHom.flip.obj (𝟙_ Flq))
      (SheafOfModules.toSheaf (ringCatSheaf (O.over q))) d _ _ (natural d V v)⟩

end HodgeAtoms.Stack.CotangentLocal
