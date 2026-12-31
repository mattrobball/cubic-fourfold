module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The chart evaluation is the functional of the composite point on the
original scheme test, before postcomposition by the identity. -/
@[blueprint "HodgeAtoms.Stack.chartFlatPointEvaluation"]
theorem chartFlatPointEvaluation {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (N : QuasicoherentSheaf (AsSmall.down.obj q).base.left) (V : Over q) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    ∀ (x : test.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X)
      (ξ : (SheafOfModules.dual M).val.obj (op V)),
    isChartFlatDualPoint F site q rfl N V x ξ →
    ∀ (W : Over q) (f : W ⟶ V) (s : M.val.obj (op W))
      (k : p.obj W ⟶ test.obj V), k.left = (p.map f).left →
      let m := (((real.choose_spec.choose_spec.2.choose.hom.app N).app (op W)) s).down
      (real.choose.hom.app (op W) (evaluateSheafDualSection R M W s
        ((SheafOfModules.dual M).val.map f.op ξ))).down =
        (relativeSpecSymmetricAlgebraPullbackHomEquiv N (p.obj W) (k ≫ x)).val.app (op ⊤) m := by
  intro down p test real M R x ξ hx W f s k hk m
  unfold isChartFlatDualPoint at hx
  dsimp only at hx
  have val := hx W f s
  have law : ∀ {U : Scheme.{0}} (L : QuasicoherentSheaf U) {A B : Over U}
      (i : A ⟶ B) (y : B ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op L)).X)
      (u : A.left ⟶ B.left) (hu : u ≫ B.hom = A.hom) (_ : i.left = u),
      relativeSpecSymmetricAlgebraPullbackHomEquiv L A (i ≫ y) =
        (Scheme.Modules.pullbackCongr hu.symm).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp u B.hom).inv.app L.obj ≫
          (Scheme.Modules.pullback u).map (relativeSpecSymmetricAlgebraPullbackHomEquiv L B y) ≫
          (Scheme.Modules.pullbackObjUnitIso u).hom := by
    rintro U L A B i y _ hu rfl
    rw [relativeSpecSymmetricAlgebraPullbackHomEquiv_comp]
    have he : ∀ {Z : Scheme.{0}} (a b : Z ⟶ U) (h : a = b),
        (Scheme.Modules.pullbackCongr h).inv = (Scheme.Modules.pullbackCongr h.symm).hom := by
      rintro Z a _ rfl
      rfl
    rw [he]
  erw [law N k x (p.map f).left (by rw [← hk, Over.w]) hk]
  erw [val]

end HodgeAtoms.Stack

