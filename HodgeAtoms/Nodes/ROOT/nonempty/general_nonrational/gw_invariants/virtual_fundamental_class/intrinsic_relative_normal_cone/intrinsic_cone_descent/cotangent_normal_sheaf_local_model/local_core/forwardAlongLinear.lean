module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlong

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
/-- A representation along a linear comparison of the dual quotient gives the data of a
linear model. -/
theorem ChartForwardAlong.exists_linearModel {Base U : Scheme.{0}}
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
    let e := cotangentBigFlatSiteEquivalence F
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
    let θ := Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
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
    let Z := conormalTranslationQuotient d
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} π u)
    ∀ (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
      (pH : Points(F, U, q, sameScheme, H, ad.left)) (pE : Points(F, U, q, sameScheme, E, ad.right))
      (s : K ⟶ (Over.forget q).op.toPseudofunctor.comp P),
      ChartForwardAlong F hF hStk P π u d φ n ad pH pE s →
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => pH.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => pE.hom.app (op V) (ULift.up x)) →
      IsLinearQuotientSlice O q trunc dual s →
    ∃ (G : Z.X.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests F q sameScheme) G.functor)
      (c : K ⟶ (Over.forget q).op.toPseudofunctor.comp P),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => g.groupPoints.hom.app (op V) (ULift.up x)) ∧
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => g.conePoints.hom.app (op V) (ULift.up x)) ∧
      IsLinearQuotientSlice O q trunc dual c ∧
      ∃ h : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ b,
      let s := eqToIso h
      let V := G.functor ⋙ map c ⋙ sliceTotalComparison P q
      ∃ α : map φ ⋙ L ⋙ n ≅ V ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q,
        ∀ x, let y := (map φ).obj x
             (∀ f : R.obj y ⟶ idU, (α.hom.app x).base ≫ (G.functor.obj x).base.hom =
               s.hom.app (L.obj y) ≫ b.map
                 ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ j.hom.app w) ∧
             B.map (α.inv.app x).base ≫ B.map (s.hom.app (L.obj y)) ≫
               θ.hom.app ((map π).obj (L.obj y)) = (g.base.inv.app x).left ≫ eqToHom x.fiber.2 := by
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  intro O t J P e C b B j θ idU w q sameScheme Oq Flq toFlat dual ad K Z L R n pH pE s
    along idH idE linear
  obtain ⟨G, g, z, h, hH, hE, hz, hα⟩ := along.realizes
  obtain ⟨α, hα⟩ := IsForwardOverSlice.exists_iso_sliceExtension F hF hStk π u P n b C j B h θ
    G z s φ hα
  refine ⟨G, g, s, ?_, ?_, linear, h, α, fun x => ⟨?_, (hα x).2.trans (hz x)⟩⟩
  · rw [hH]
    exact idH
  · rw [hE]
    exact idE
  · with_reducible_and_instances exact (hα x).1

end HodgeAtoms.Stack.CotangentLocal
