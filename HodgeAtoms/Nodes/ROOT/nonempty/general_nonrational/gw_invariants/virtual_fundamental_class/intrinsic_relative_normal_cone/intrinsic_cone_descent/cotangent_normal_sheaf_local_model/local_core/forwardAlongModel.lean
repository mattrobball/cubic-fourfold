module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlong
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlongLinear

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The object of the big flat site given by a scheme over the stack. -/
set_option quotPrecheck false in
local notation "slicePoint(" F ", " u ", " U ")" =>
  ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck))

set_option quotPrecheck false in
local notation "sliceObject(" F ", " u ", " U ")" =>
  ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj slicePoint(F, u, U))

/- Points of a relative symmetric spectrum, read as the sections of a sheaf on a slice. -/
set_option quotPrecheck false in
local notation "Points(" F ", " W ", " q ", " hq ", " E ", " B ")" =>
  ((normalSheafChartTests (U := W) F q hq).op ⋙
      yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp W).obj (op E)).X ⋙ uliftFunctor.{1,0} ≅
    (B).obj ⋙ forget AddCommGrpCat.{1})

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A representation along a linear comparison of the dual quotient is a linear model. -/
theorem ChartForwardAlong.linearModel {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0,1,1})))
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u)) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := site.structureSheafAsSmall.{0,1,1}
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let P := abelianQuotientStack J t.left t.right t.hom
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let idU : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj idU
    let q := C.obj w
    let sameScheme : (AsSmall.down.obj q).base.left = U := w.fiber.2
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    ∀ (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
      (pH : Points(F, U, q, sameScheme, H, ad.left)) (pE : Points(F, U, q, sameScheme, E, ad.right))
      (s : K ⟶ (Over.forget q).op.toPseudofunctor.comp P),
      ChartForwardAlong F hF hStk P π u d φ n ad pH pE s →
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => pH.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => pE.hom.app (op V) (ULift.up x)) →
      IsLinearQuotientSlice O q trunc dual s →
      ChartForwardLinearModel F hF hStk site trunc π u d φ n :=
  fun n pH pE s along idH idE linear =>
    ⟨ChartForwardAlong.exists_linearModel F hF hStk site trunc π u d φ n pH pE s along idH idE
      linear⟩

end HodgeAtoms.Stack.CotangentLocal
