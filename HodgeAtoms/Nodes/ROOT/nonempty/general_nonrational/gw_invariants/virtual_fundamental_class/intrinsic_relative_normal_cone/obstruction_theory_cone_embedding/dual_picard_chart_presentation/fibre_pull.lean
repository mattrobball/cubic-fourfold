module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.slice_translation.api
import StacksFrontier.AlgebraicGeometry.Descent.ZariskiModuleChartComparison

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

private theorem trivialQuotientSliceTranslation_inv_pull {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    (T R : Over U) (f : R ⟶ T) (p q : T ⟶ P)
    (g : T ⟶ G) (h : p = lift g q ≫ γ[G, P])
    (p' q' : R ⟶ P) (g' : R ⟶ G) (hp : f ≫ p = p') (hq : f ≫ q = q') (hg : f ≫ g = g')
    (h' : p' = lift g' q' ≫ γ[G, P]) :
    let Q := quotientSlice G P
    let M := trivialQuotientStackObj G P
    pullHom (F := Q) (M₁ := M) (M₂ := M) (f₁ := q) (f₂ := p)
      ((trivialQuotientStackObjAtIsoPullback G P T q).inv ≫
        (trivialQuotientStackObjAtTranslationIso G P T g p q h).inv ≫
        (trivialQuotientStackObjAtIsoPullback G P T p).hom) f q' p' hq hp =
      (trivialQuotientStackObjAtIsoPullback G P R q').inv ≫
        (trivialQuotientStackObjAtTranslationIso G P R g' p' q' h').inv ≫
        (trivialQuotientStackObjAtIsoPullback G P R p').hom := by
  subst p' q' g'
  intro Q M
  let a := (trivialQuotientStackObjAtIsoPullback G P T p).symm ≪≫
    trivialQuotientStackObjAtTranslationIso G P T g p q h ≪≫
    trivialQuotientStackObjAtIsoPullback G P T q
  let b := (trivialQuotientStackObjAtIsoPullback G P R (f ≫ p)).symm ≪≫
    trivialQuotientStackObjAtTranslationIso G P R (f ≫ g) (f ≫ p) (f ≫ q) h' ≪≫
    trivialQuotientStackObjAtIsoPullback G P R (f ≫ q)
  have hc := Stacks.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_inv_eq
    (F := Q) (M₁ := M) (M₂ := M) (f₁ := p) (f₂ := q)
    a f (gf₁ := f ≫ p) (gf₂ := f ≫ q) rfl rfl (e' := b)
    (trivialQuotientSliceTranslation_pull G P T R f p q g h h')
  simp only [a, b, Iso.trans_inv, Iso.symm_inv, Category.assoc] at hc
  exact hc

/-- Restricting a translation to a test scheme restricts its parameter. -/
theorem trivialQuotientFibreTranslation_pull {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C : Over U} (e : C ⟶ P) (T : Over U) (x y : T ⟶ C)
    (g : T ⟶ G) (hg : y ≫ e = lift g (x ≫ e) ≫ γ[G, P])
    (R : Over U) (f : R ⟶ T) (x' y' : R ⟶ C) (g' : R ⟶ G)
    (hx : f ≫ x = x') (hy : f ≫ y = y') (h : f ≫ g = g')
    (hg' : y' ≫ e = lift g' (x' ≫ e) ≫ γ[G, P]) :
    let Q := quotientSlice G P
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom (trivialQuotientStackObj G P)
    let pt := (X.map e.left.op.toLoc).toFunctor.obj ξ
    pullHom (F := X) (M₁ := pt) (M₂ := pt) (f₁ := x.left) (f₂ := y.left)
      (trivialQuotientFibreTranslation G P e T x y g hg) f.left x'.left y'.left
      (congrArg (fun t : R ⟶ C => t.left) hx) (congrArg (fun t : R ⟶ C => t.left) hy) =
      trivialQuotientFibreTranslation G P e R x' y' g' hg' := by
  intro Q X ξ pt
  rw [trivialQuotientFibreTranslation_formula, trivialQuotientFibreTranslation_formula]
  erw [sliceCoordinateArrow_pullHom Q e x y (trivialQuotientStackObj G P) _ f x' y' hx hy]
  exact congrArg (sliceCoordinateArrow Q e x' y' (trivialQuotientStackObj G P))
    (trivialQuotientSliceTranslation_inv_pull G P T R f (y ≫ e) (x ≫ e) g hg
      (y' ≫ e) (x' ≫ e) g' (by rw [← hy, Category.assoc]) (by rw [← hx, Category.assoc]) h hg')

end HodgeAtoms.Stack
