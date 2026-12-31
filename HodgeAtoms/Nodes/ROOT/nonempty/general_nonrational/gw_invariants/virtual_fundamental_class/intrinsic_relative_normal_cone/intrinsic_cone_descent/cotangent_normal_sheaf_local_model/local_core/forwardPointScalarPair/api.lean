module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_evaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDualScalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEvaluation

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartPointScalarPair {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    : let U := (AsSmall.down.obj q).base.left
      let R := site.structureSheafAsSmall.{0,1,1}.over q
      let real := flatSlice_vectorModuleRealization F site q
      let test := normalSheafChartTests F q (rfl : (AsSmall.down.obj q).base.left = U)
      ∀ (N : QuasicoherentSheaf U) (V : Over q)
        (x : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
        (r : (ringCatSheaf R).obj.obj (op V)),
      let M := real.choose_spec.choose.obj N
      let rings := real.choose
      let z := CartesianMonoidalCategory.lift
        ((AffineSpace.homAsOverEquiv (test.obj V)).symm
          (fun _ => (rings.hom.app (op V) r).down)) x ≫ relativeSpecSymmetricAlgebraSMul N
      ∀ (y t : (SheafOfModules.dual M).val.obj (op V)),
      isChartFlatDualPoint F site q rfl N V z y →
      isChartFlatDualPoint F site q rfl N V x t →
      ∀ (W : Over q) (g : W ⟶ V) (s : M.val.obj (op W)),
      (rings.hom.app (op W) (evaluateSheafDualSection R M W s
        ((SheafOfModules.dual M).val.map g.op y))).down =
      (test.map g).left.appTop (rings.hom.app (op V) r).down *
        (show Γ((test.obj W).left, ⊤) from (rings.hom.app (op W) (evaluateSheafDualSection R M W s
          ((SheafOfModules.dual M).val.map g.op t))).down) := by
  intro U R real test N V x r M rings z y t hy ht W g s
  let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let proj := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj q).base
  let i : proj.obj W ⟶ test.obj V := Over.homMk (proj.map g).left (by
    change (proj.map g).left ≫ ((proj.obj V).hom ≫ 𝟙 _) = (proj.obj W).hom
    rw [Category.comp_id, Over.w])
  let m := ((real.choose_spec.choose_spec.2.choose.hom.app N).app (op W) s).down
  exact chartScalarEvaluation N i x (rings.hom.app (op V) r).down m _ _
    (chartFlatPointEvaluation F site q N V z y hy W g s i rfl)
    (chartFlatPointEvaluation F site q N V x t ht W g s i rfl)

end HodgeAtoms.Stack.CotangentLocal
