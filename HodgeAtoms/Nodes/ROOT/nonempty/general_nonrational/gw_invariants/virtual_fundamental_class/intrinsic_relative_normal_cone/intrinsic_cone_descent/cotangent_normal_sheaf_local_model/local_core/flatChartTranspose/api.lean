module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartPairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_cone_smooth_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The map specified on symmetric spectrum points transposes the
pullback of sections on every test. -/
theorem flatSliceChartTranspose
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let V := (down.obj U).base.left
    let V' := (down.obj U').base.left
    let f := (down.map g).base.left
    let p' := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U').base
    let r := flatSlice_vectorModuleRealization F site U
    let r' := flatSlice_vectorModuleRealization F site U'
    let G := r.choose_spec.choose
    let G' := r'.choose_spec.choose
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    ∀ (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj),
    ∀ (μ : (SheafOfModules.overMap (ringCatSheaf T) g).obj (G.obj M) ⟶ G'.obj N),
    (∀ (B : Over U') (x : (G.obj M).val.obj (op ((Over.map g).obj B))),
      let h := (p'.obj B).hom
      ((e'.hom.app N).app (op B) (μ.val.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map d).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app M.obj).app ⊤
            (((e.hom.app M).app (op ((Over.map g).obj B)) x).down))) →
    ∀ (p : (normalSheafChartTests F U rfl).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj M))).obj ⋙ forget AddCommGrpCat.{1})
      (p' : (normalSheafChartTests F U' rfl).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj N))).obj ⋙ forget AddCommGrpCat.{1})
      (l : (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj N)) ⟶
        ((down.inducedTopology site.siteTopology).overMapPullback AddCommGrpCat.{1} g).obj
          ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj M)))),
    isChartFlatDualPointIdentification F site U rfl M (fun B x => p.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' rfl N (fun B x => p'.hom.app (op B) (ULift.up x)) →
    (∀ (B : Over U') (x : (normalSheafChartTests F U' rfl).obj B ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X)
      (y : (normalSheafChartTests F U rfl).obj ((Over.map g).obj B) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X),
    y.left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj M ⟶ N from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app M ≫ d⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f M).left →
      l.hom.app (op B) (p'.hom.app (op B) (ULift.up x)) =
        p.hom.app (op ((Over.map g).obj B)) (ULift.up y)) →
    ∀ (B : Over U') (ξ : (SheafOfModules.dual.{1} (G'.obj N)).val.obj (op B))
      (z : (G.obj M).val.obj (op ((Over.map g).obj B))),
      evaluateSheafDualSection (T.over U) (G.obj M) ((Over.map g).obj B) z (l.hom.app (op B) ξ) =
      evaluateSheafDualSection (T.over U') (G'.obj N) B (μ.val.app (op B) z) ξ := by
  intro T down V V' f pr r r' G G' e e' M N d μ hμ p p' l hp hp' hl B ξ z
  obtain ⟨⟨x⟩, rfl⟩ := (ConcreteCategory.bijective_of_isIso (p'.hom.app (op B))).2 ξ
  let i := (Over.mapId V').inv.app (pr.obj B)
  obtain ⟨y, he, _⟩ := relativeSpecSymmetricAlgebraPoint_transition f M N d (pr.obj B) (i ≫ x)
  let q := Over.post (X := U) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj U).base
  let j := (Over.mapId V).hom.app (q.obj ((Over.map g).obj B))
  have hx := isChartFlatDualPointIdentification.apply F site U' rfl N _ hp' B x
  have hy := isChartFlatDualPointIdentification.apply F site U rfl M _ hp ((Over.map g).obj B) (j ≫ y)
  have hxy : (j ≫ y).left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj M ⟶ N from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app M ≫ d⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f M).left := by
    change 𝟙 _ ≫ y.left = _
    rw [Category.id_comp, he]
    change (𝟙 _ ≫ x.left) ≫ _ = _
    rw [Category.id_comp]
  rw [hl B x (j ≫ y) hxy]
  exact flatSliceChartPairing F site g M N d μ hμ B x (j ≫ y) _ _ hx hy hxy z

end HodgeAtoms.Stack
