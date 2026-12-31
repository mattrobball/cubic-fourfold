module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_cone_smooth_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on a flat chart is compatible with a module map from a
pullback and the corresponding morphism of symmetric spectra. -/
theorem flatSliceChartPairing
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
    ∀ (B : Over U') (x : (normalSheafChartTests F U' rfl).obj B ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X)
      (y : (normalSheafChartTests F U rfl).obj ((Over.map g).obj B) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X)
      (ξ : (SheafOfModules.dual (G'.obj N)).val.obj (op B))
      (η : (SheafOfModules.dual (G.obj M)).val.obj (op ((Over.map g).obj B))),
    isChartFlatDualPoint F site U' rfl N B x ξ →
    isChartFlatDualPoint F site U rfl M ((Over.map g).obj B) y η →
    y.left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj M ⟶ N from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app M ≫ d⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f M).left →
    ∀ z : (G.obj M).val.obj (op ((Over.map g).obj B)),
      evaluateSheafDualSection (T.over U) (G.obj M) ((Over.map g).obj B) z η =
      evaluateSheafDualSection (T.over U') (G'.obj N) B (μ.val.app (op B) z) ξ := by
  intro T down V V' f p' r r' G G' e e' M N d μ hμ B x y ξ η hx hy hxy z
  let p := Over.post (X := U) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj U).base
  let C := (Over.map g).obj B
  let i := (Over.mapId V').inv.app (p'.obj B)
  let j := (Over.mapId V).inv.app (p.obj C)
  have h₁ := chartFlatPointEvaluation F site U' N B x ξ hx B (𝟙 _) (μ.val.app (op B) z) i
    (by rw [p'.map_id]; rfl)
  have h₂ := chartFlatPointEvaluation F site U M C y η hy C (𝟙 _) z j
    (by rw [p.map_id]; rfl)
  rw [op_id, (SheafOfModules.dual (G'.obj N)).val.map_id] at h₁
  rw [op_id, (SheafOfModules.dual (G.obj M)).val.map_id] at h₂
  obtain ⟨y', he, hf⟩ := relativeSpecSymmetricAlgebraPoint_transition f M N d (p'.obj B) (i ≫ x)
  have eq : y' = j ≫ y := by
    apply Over.OverMorphism.ext
    rw [he]
    change (𝟙 _ ≫ x.left) ≫ _ = 𝟙 _ ≫ y.left
    rw [Category.id_comp, Category.id_comp, hxy]
  subst y'
  apply (ConcreteCategory.bijective_of_isIso (r'.choose.hom.app (op B))).1
  apply ULift.ext
  refine (flatSliceChartScalar F site g B _).trans (h₂.trans (Eq.trans ?_ h₁.symm))
  dsimp only
  erw [hf, hμ B z]
  rfl

end HodgeAtoms.Stack
