module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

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

set_option backward.isDefEq.respectTransparency false in
/-- A chart map is represented along a comparison `s` of an abelian quotient stack on
the chart slice with the restriction of the global stack `P`. The abelian quotient
models the geometric quotient through the given identifications of points, and the
identification of the two projections to `P` respects the arrow to the chart point and
the underlying scheme of the geometric model. -/
structure ChartForwardAlong {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (P : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2})
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u))
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    {J : GrothendieckTopology (Over sliceObject(F, u, U))}
    (ad : Arrow (Sheaf J AddCommGrpCat.{1}))
    (pH : Points(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, H, ad.left))
    (pE : Points(F, U, sliceObject(F, u, U), slicePoint(F, u, U).fiber.2, E, ad.right))
    (s : abelianQuotientStack J ad.left ad.right ad.hom ⟶
      (Over.forget sliceObject(F, u, U)).op.toPseudofunctor.comp P) : Prop where
  realizes :
    let e := cotangentBigFlatSiteEquivalence F
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
    let θ := Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
    let w := slicePoint(F, u, U)
    let q := sliceObject(F, u, U)
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    ∃ (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
        (abelianQuotientStack J ad.left ad.right ad.hom).CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests (U := U) F q w.fiber.2) G.functor)
      (z : G.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget q ⋙ B ≅
        Pseudofunctor.CoGrothendieck.forget (conormalTranslationQuotient d).X.toSchPseudofunctor)
      (h : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ b),
      g.groupPoints = pH ∧ g.conePoints = pE ∧
      (∀ x, z.hom.app x = (g.base.inv.app x).left ≫ eqToHom x.fiber.2) ∧
      IsForwardOverSlice π u P n b B (eqToIso h) θ G.functor z s (j.app w) φ

end HodgeAtoms.Stack.CotangentLocal
