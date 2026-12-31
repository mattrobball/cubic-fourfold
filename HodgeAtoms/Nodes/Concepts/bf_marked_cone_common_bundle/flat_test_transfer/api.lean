module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_evaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Scheme.Modules

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a dual section representing a point, in the case where the
chart scheme is the underlying scheme of the chart itself. -/
theorem markedDualPointRestriction_rfl {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (N : QuasicoherentSheaf (AsSmall.down.obj q).base.left) (W V : Over q) (f : V ⟶ W) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    ∀ (x : test.obj W ⟶ ((relativeSpecSymmetricAlgebraAddGrp _).obj (op N)).X)
      (ξ : (SheafOfModules.dual M).val.obj (op W)),
    isChartFlatDualPoint F site q rfl N W x ξ →
    isChartFlatDualPoint F site q rfl N V (test.map f ≫ x)
      ((SheafOfModules.dual M).val.map f.op ξ) := by
  intro down p test real M R x ξ hx
  unfold isChartFlatDualPoint
  intro W₀ g s
  dsimp only
  let k : p.obj W₀ ⟶ test.obj W := Over.homMk (p.map (g ≫ f)).left (by
    change (p.map (g ≫ f)).left ≫ ((p.obj W).hom ≫ 𝟙 _) = _
    rw [Category.comp_id, Over.w])
  let i : p.obj W₀ ⟶ test.obj V := Over.homMk (p.map g).left (by
    change (p.map g).left ≫ ((p.obj V).hom ≫ 𝟙 _) = _
    rw [Category.comp_id, Over.w])
  have hik : i ≫ test.map f = k := by
    apply Over.OverMorphism.ext
    change (p.map g).left ≫ (p.map f).left = (p.map (g ≫ f)).left
    rw [← Over.comp_left, ← Functor.map_comp]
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
  have hR := law N i (test.map f ≫ x) (p.map g).left (Over.w i) rfl
  rw [← Category.assoc, hik] at hR
  have heval := chartFlatPointEvaluation F site q N W x ξ hx W₀ (g ≫ f) s k rfl
  dsimp only at heval
  rw [op_comp, PresheafOfModules.map_comp_apply] at heval
  refine heval.trans ?_
  erw [hR]

end HodgeAtoms.Stack
