module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api

public section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Evaluating the restricted dual section recovers the given component on the slice. -/
@[blueprint "HodgeAtoms.Stack.evaluateSheafDualSection_ihom_symm"]
theorem evaluateSheafDualSection_ihom_symm
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} (M : SheafOfModules.{w} (ringCatSheaf R))
    {V W : C} (φ : M.over V ⟶ (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))).over V)
    (f : W ⟶ V) (s : M.val.obj (op W)) :
    evaluateSheafDualSection R M W s ((SheafOfModules.dual M).val.map f.op
      ((M.ihomObjEquiv (𝟙_ _) V).symm φ)) = φ.val.app (op (Over.mk f)) s := by
    let O := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))
    let ξ := (M.ihomObjEquiv O V).symm φ
    refine (evaluateSheafDualSection_eq M W s _).trans ?_
    refine (SheafOfModules.ihomObjEquiv_map_app M O ξ f (𝟙 W) s).trans ?_
    have he : M.ihomObjEquiv O V ξ = φ := (M.ihomObjEquiv O V).apply_symm_apply φ
    rw [he]
    exact congrArg (fun g : W ⟶ V => (show O.val.obj (op W) from φ.val.app (op (Over.mk g)) s)) (Category.id_comp f)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The dual section corresponding to a map on the slice represents a point precisely
when the components of the map are the pulled-back functionals of the point. -/
@[blueprint "HodgeAtoms.Stack.isChartFlatDualPoint_iff_ihom"]
theorem isChartFlatDualPoint_iff_ihom {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck) :
  let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let U := (down.obj q).base.left
  let R := site.structureSheafAsSmall.{0,1,1}.over q
  let realization := flatSlice_vectorModuleRealization F site q
  ∀ (N : QuasicoherentSheaf U) (V : Over q)
    (point : (normalSheafChartTests F q rfl).obj V ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X),
  let M := realization.choose_spec.choose.obj N
  let O := 𝟙_ (SheafOfModules.{1} (ringCatSheaf R))
  ∀ φ : M.over V ⟶ O.over V,
  isChartFlatDualPoint F site q rfl N V point ((M.ihomObjEquiv O V).symm φ) ↔
  let proj := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj q).base
  let test := normalSheafChartTests F q (rfl : U = U)
  let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv N (test.obj V) point
  let rings := realization.choose
  let modules := realization.choose_spec.choose_spec.2.choose
  ∀ (W : Over q) (f : W ⟶ V) (s : M.val.obj (op W)),
    let h : (proj.obj W).left ⟶ (test.obj V).left := (proj.map f).left
    let hw : h ≫ (test.obj V).hom = (proj.obj W).hom := by
      change (proj.map f).left ≫ ((proj.obj V).hom ≫ 𝟙 U) = (proj.obj W).hom
      rw [Category.comp_id, Over.w]
    let ℓW := (Scheme.Modules.pullbackCongr hw.symm).hom.app N.obj ≫
      (Scheme.Modules.pullbackComp h (test.obj V).hom).inv.app N.obj ≫
      (Scheme.Modules.pullback h).map ℓ ≫ (Scheme.Modules.pullbackObjUnitIso h).hom
    let m := (((modules.hom.app N).app (op W)) s).down
    ((rings.hom.app (op W)) (φ.val.app (op (Over.mk f)) s)).down =
      ℓW.val.app (op ⊤) m := by
  intro down U R realization N V point M O φ
  unfold isChartFlatDualPoint
  dsimp only
  refine forall_congr' fun W => forall_congr' fun f => forall_congr' fun s => ?_
  erw [evaluateSheafDualSection_ihom_symm M φ f s]

end HodgeAtoms.Stack
