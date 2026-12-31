module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_arrow

public noncomputable section

open TauCeti.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false


/-- A schematic presentation on the target of a marked test arrow induces
one on the source, with the pulled family and all its sections. -/
theorem contact_pullback_curve_chart {n : ℕ} {x y : (markedCurveStack.{u} n).CoGrothendieck}
    (t : x ⟶ y) (P : PointedPrestableFamily y.base n)
    (e : (familyOf y.fiber).space.left.obj ≅ yoneda.obj P.total)
    (hb : e.hom ≫ yoneda.map P.toBase = (familyOf y.fiber).space.hom.hom)
    (hm : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf y.fiber).marking j).hom) :
    let R := P.pullback t.base
    ∃ d : (familyOf x.fiber).space.left.obj ≅ yoneda.obj R.total,
      d.hom ≫ yoneda.map R.toBase = (familyOf x.fiber).space.hom.hom ∧
      ∀ j, yoneda.map (R.marking j) ≫ d.inv = ((familyOf x.fiber).marking j).hom := by
  intro R
  obtain ⟨h, marks⟩ := markedLift_arrow_cartesian t
  let A := familyOf x.fiber
  let B := familyOf y.fiber
  let p := (familyHom t.fiber).left.hom ≫
    pullback.fst B.space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  have h₁ : IsPullback (p ≫ e.hom) A.space.hom.hom (yoneda.map P.toBase) (yoneda.map t.base) :=
    h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans hb.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let π : R.total ⟶ P.total := pullback.fst P.toBase t.base
  have h₂ : IsPullback (yoneda.map π) (yoneda.map R.toBase) (yoneda.map P.toBase)
      (yoneda.map t.base) := (IsPullback.of_hasPullback P.toBase t.base).map yoneda
  let d := h₁.isoIsPullback _ _ h₂
  have hd : d.hom ≫ yoneda.map R.toBase = A.space.hom.hom := h₁.isoIsPullback_hom_snd _ _ h₂
  have hp : d.hom ≫ yoneda.map π = p ≫ e.hom := h₁.isoIsPullback_hom_fst _ _ h₂
  refine ⟨d, hd, fun j => ?_⟩
  apply (cancel_mono d.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply h₂.hom_ext
  · rw [← Functor.map_comp, Category.assoc, hp, ← Category.assoc]
    have hj : R.marking j ≫ π = t.base ≫ P.marking j := P.pullback_marking_fst t.base j
    have mk : (A.marking j).hom ≫ p = yoneda.map t.base ≫ (B.marking j).hom := marks j
    rw [hj, Functor.map_comp, mk]
    change _ = (yoneda.map t.base ≫ ((familyOf y.fiber).marking j).hom) ≫ e.hom
    rw [← hm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [← Functor.map_comp, R.marking_comp_toBase, CategoryTheory.Functor.map_id,
      Category.assoc, hd]
    exact (congrArg (fun i : AlgSpace.ofScheme.obj x.base ⟶ AlgSpace.ofScheme.obj x.base => i.hom) (A.marking_comp_hom j)).symm

end HodgeAtoms.Stack
