module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlong
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardGeometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOfSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_quotient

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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison of slices which is an equivalence on fibres and an equivalence
from the normal stack onto the total global stack give the chart map. -/
theorem exists_chartForwardAlong {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (P : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2})
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (u : StackInGroupoids.Hom (schemeStack U) (StackOver.ofSlice F hF hStk).X)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.IsEquivalence] :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let e := cotangentBigFlatSiteEquivalence F
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    let w := slicePoint(F, u, U)
    let q := sliceObject(F, u, U)
    ∀ (ad : Arrow (Sheaf (J.over q) AddCommGrpCat.{1}))
      (pH : Points(F, U, q, w.fiber.2, H, ad.left)) (pE : Points(F, U, q, w.fiber.2, E, ad.right)),
      PointsAdd(F, U, q, w.fiber.2, H, pH) → PointsAdd(F, U, q, w.fiber.2, E, pE) →
      PointsMap(F, U, q, w.fiber.2, d, ad, pH, pE) →
    ∀ (s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp P),
      (∀ V, (s.app V).toFunctor.IsEquivalence) →
      n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ b →
    ∃ φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u),
      φ.IsFiberwiseEquiv ∧
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅
        (conormalTranslationQuotient d).toBase) ∧
      ChartForwardAlong F hF hStk P π u d φ n ad pH pE s := by
  letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  intro J e b w q ad pH pE addH addE natural s hs h
  let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
  let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
  let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
  let θ := Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
  have : b.IsEquivalence := by
    have := sliceExtensionTotalComparison_isEquivalence F
    have : (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck).IsEquivalence :=
      (AsSmall.equiv (C := F.CoGrothendieck)).isEquivalence_functor
    unfold b; infer_instance
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d
  obtain ⟨G, g, hg, hc⟩ := conormalTranslationQuotient_of_points (U := U) F site q w.fiber.2 d hH
    ad pH pE addH addE natural
  obtain ⟨z, hz, hz'⟩ := chartForwardGeometricProjection (U := U) F q w.fiber.2 _
    (G.functor ⋙ Pseudofunctor.CoGrothendieck.forget _) g.base
  obtain ⟨φ, hf, hb, hα⟩ := exists_isForwardOverSlice (X := (StackOver.ofSlice F hF hStk).X) π u (conormalTranslationQuotient d).toBase
    P n b B (eqToIso h) θ G z s hs (j.app w) (by
      intro x
      have hw : B.map (j.inv.app w) ≫ θ.hom.app w = eqToHom w.fiber.2 := by
        change B.map (j.inv.app w) ≫ B.map (j.hom.app w) ≫ eqToHom w.fiber.2 = _
        rw [← B.map_comp_assoc, j.inv_hom_id_app, B.map_id, Category.id_comp]
      change z.inv.app x ≫ B.map (G.functor.obj x).base.hom ≫ B.map (j.inv.app w) ≫ θ.hom.app w = _
      rw [hw]
      exact hz' x)
  exact ⟨φ, hf, hb, ⟨⟨G, g, z, h, hg, hc, hz, hα⟩⟩⟩

end HodgeAtoms.Stack.CotangentLocal
