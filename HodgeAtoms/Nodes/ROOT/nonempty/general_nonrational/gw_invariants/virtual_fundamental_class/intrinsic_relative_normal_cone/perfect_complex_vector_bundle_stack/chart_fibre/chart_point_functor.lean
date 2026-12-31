module
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

/-! # The chart-point functor

Given a pseudofunctor `F` of groupoids over a base scheme `S`, a scheme `W`, a morphism
`cW : W ⟶ S` and an object `yW` of the fiber of `F` over the slice object `Over.mk cW`, the
chart-point functor
`Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))` sends `t` to the slice
over the fiber object obtained by pulling `yW` back along the map
`Over.mk (t.hom ≫ cW) ⟶ Over.mk cW`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

section ChartPoint

variable {S : Scheme.{0}} {W : Scheme.{0}}
variable (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
variable (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)

/-- The chart point of `F` over `cW`, as an object of the total category of `F`. -/
abbrev chartPointObj : F.CoGrothendieck := ⟨Over.mk cW, yW⟩

/-- The chart point of `F` over `cW`, universe-lifted into the small model. -/
abbrev chartPointUpObj : AsSmall.{1} F.CoGrothendieck :=
  AsSmall.up.obj (chartPointObj F cW yW)

/-- The projection from the base object over `t` to the base object of the chart point. -/
abbrev chartPointMap (t : Over W) : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW :=
  Over.homMk t.hom rfl

/-- The fiber object of `F` over `t` obtained by pulling the chart point back. -/
noncomputable abbrev chartPointPullback (t : Over W) : F.CoGrothendieck :=
  Pseudofunctor.CoGrothendieck.domainCartesianLift yW (chartPointMap cW t)

/-- The cartesian lift of the chart point over `t`. -/
noncomputable abbrev chartPointPullbackMap (t : Over W) :
    chartPointPullback F cW yW t ⟶ chartPointObj F cW yW :=
  Pseudofunctor.CoGrothendieck.cartesianLift yW (chartPointMap cW t)

/-- The cartesian lift of the chart point is strongly cartesian. -/
theorem chartPointPullbackMap_isStronglyCartesian (t : Over W) :
    Functor.IsStronglyCartesian
      (Pseudofunctor.CoGrothendieck.forget F) (chartPointMap cW t)
      (chartPointPullbackMap F cW yW t) :=
  Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift (a := yW)
    (f := chartPointMap cW t)

/-- The base map between the objects over `t` and `t'` for `s : t ⟶ t'`. -/
abbrev chartOverHomMap {t t' : Over W} (s : t ⟶ t') :
    Over.mk (t.hom ≫ cW) ⟶ Over.mk (t'.hom ≫ cW) :=
  Over.homMk s.left
    (by simpa only [Over.mk_hom, Category.assoc] using congrArg (fun g => g ≫ cW) (Over.w s))

/-- The base map between the base objects commutes with the projections to the
chart point. -/
theorem chartOverHomMap_comp_chartPointMap {t t' : Over W} (s : t ⟶ t') :
    chartOverHomMap cW s ≫ chartPointMap cW t' = chartPointMap cW t := by
  apply CategoryTheory.Comma.hom_ext
  · exact Over.w s
  · exact Subsingleton.elim _ _


set_option backward.isDefEq.respectTransparency false in
/-- The cartesian lift of the chart point is a hom lift for the composite map. -/
instance chartPoint_isHomLift {t t' : Over W} (s : t ⟶ t') :
    Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW s ≫ chartPointMap cW t') (chartPointPullbackMap F cW yW t) :=
  (chartOverHomMap_comp_chartPointMap cW s).symm ▸
    (CategoryTheory.IsHomLift.map (Pseudofunctor.CoGrothendieck.forget F)
      (chartPointPullbackMap F cW yW t))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map between the pullbacks of the chart point over `t` and `t'`,
from the cartesian universal property. -/
noncomputable def chartPointHomLift {t t' : Over W} (s : t ⟶ t') :
    chartPointPullback F cW yW t ⟶ chartPointPullback F cW yW t' where
  base := chartOverHomMap cW s
  fiber := 𝟙 _ ≫ eqToHom
      (congrArg
        (fun k : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW => (F.map k.op.toLoc).toFunctor.obj yW)
        (chartOverHomMap_comp_chartPointMap cW s)).symm ≫
    (F.mapComp (chartPointMap cW t').op.toLoc (chartOverHomMap cW s).op.toLoc).hom.toNatTrans.app yW

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map is a hom lift for the base map. -/
instance chartPointHomLift_isHomLift {t t' : Over W} (s : t ⟶ t') :
    Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW s) (chartPointHomLift F cW yW s) :=
  CategoryTheory.IsHomLift.map (Pseudofunctor.CoGrothendieck.forget F)
    (chartPointHomLift F cW yW s)

/-- The base map between the base objects at the identity is the identity. -/
theorem chartOverHomMap_id (t : Over W) :
    chartOverHomMap cW (𝟙 t) = 𝟙 (Over.mk (t.hom ≫ cW)) := by
  apply CategoryTheory.Comma.hom_ext <;> simp [chartOverHomMap]

/-- The base map between the base objects is functorial in the map of the slice. -/
theorem chartOverHomMap_comp {t t' t'' : Over W} (s : t ⟶ t') (s' : t' ⟶ t'') :
    chartOverHomMap cW (s ≫ s') = chartOverHomMap cW s ≫ chartOverHomMap cW s' := by
  apply CategoryTheory.Comma.hom_ext <;> simp [chartOverHomMap]

set_option backward.isDefEq.respectTransparency false in
/-- The base component of the comparison map is the map of base objects. -/
theorem chartPointHomLift_base {t t' : Over W} (s : t ⟶ t') :
    (chartPointHomLift F cW yW s).base = chartOverHomMap cW s := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map over `s` followed by the cartesian lift over `t'` is the cartesian
lift over `t`. -/
theorem chartPointHomLift_comp {t t' : Over W} (s : t ⟶ t') :
    chartPointHomLift F cW yW s ≫ chartPointPullbackMap F cW yW t' =
      chartPointPullbackMap F cW yW t := by
  refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · show chartOverHomMap cW s ≫ chartPointMap cW t' = chartPointMap cW t
    have hfac := CategoryTheory.IsHomLift.fac'
      (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW s ≫ chartPointMap cW t') (chartPointPullbackMap F cW yW t)
    have e1 : (CategoryTheory.IsHomLift.domain_eq
        (Pseudofunctor.CoGrothendieck.forget F)
        (chartOverHomMap cW s ≫ chartPointMap cW t') (chartPointPullbackMap F cW yW t)) =
        (rfl : (Pseudofunctor.CoGrothendieck.forget F).obj
            (chartPointPullback F cW yW t) = Over.mk (t.hom ≫ cW)) := rfl
    have e2 : (CategoryTheory.IsHomLift.codomain_eq
        (Pseudofunctor.CoGrothendieck.forget F)
        (chartOverHomMap cW s ≫ chartPointMap cW t') (chartPointPullbackMap F cW yW t)).symm =
        (rfl : Over.mk cW =
            (Pseudofunctor.CoGrothendieck.forget F).obj (chartPointObj F cW yW)) := rfl
    rw [e1, e2, CategoryTheory.eqToHom_refl _ _, CategoryTheory.eqToHom_refl _ _] at hfac
    change (Pseudofunctor.CoGrothendieck.forget F).map (chartPointPullbackMap F cW yW t) =
      𝟙 (Over.mk (t.hom ≫ cW)) ≫ (chartOverHomMap cW s ≫ chartPointMap cW t') ≫
        𝟙 (Over.mk cW) at hfac
    simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] at hfac
    exact hfac.symm
  · simp [chartPointHomLift, chartPointPullbackMap, chartPointPullback,
      ← CategoryTheory.Cat.Hom₂.comp_app]

set_option linter.style.haveILetI false in
/-- The comparison map at the identity of `t` is the identity. -/
theorem chartPointHomLift_id (t : Over W) :
    chartPointHomLift F cW yW (𝟙 t) = 𝟙 (chartPointPullback F cW yW t) := by
  have hg : chartOverHomMap cW (𝟙 t) = 𝟙 (Over.mk (t.hom ≫ cW)) := chartOverHomMap_id cW t
  haveI h1 : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW (𝟙 t)) (chartPointHomLift F cW yW (𝟙 t)) :=
    chartPointHomLift_isHomLift F cW yW (𝟙 t)
  haveI h2 : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW (𝟙 t)) (𝟙 (chartPointPullback F cW yW t)) := by
    rw [hg]
    exact CategoryTheory.IsHomLift.id rfl
  haveI := chartPointPullbackMap_isStronglyCartesian F cW yW t
  exact Functor.IsStronglyCartesian.ext (p := Pseudofunctor.CoGrothendieck.forget F)
    (f := chartPointMap cW t) (φ := chartPointPullbackMap F cW yW t)
    (g := chartOverHomMap cW (𝟙 t)) (ψ := chartPointHomLift F cW yW (𝟙 t))
    (ψ' := 𝟙 (chartPointPullback F cW yW t))
    (by rw [chartPointHomLift_comp]; simp)

set_option linter.style.haveILetI false in
/-- The comparison map is functorial in the map of the slice. -/
theorem chartPointHomLift_comp_hom {t t' t'' : Over W} (s : t ⟶ t') (s' : t' ⟶ t'') :
    chartPointHomLift F cW yW (s ≫ s') =
      chartPointHomLift F cW yW s ≫ chartPointHomLift F cW yW s' := by
  have hg : chartOverHomMap cW (s ≫ s') =
      chartOverHomMap cW s ≫ chartOverHomMap cW s' := chartOverHomMap_comp cW s s'
  haveI h1 : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW (s ≫ s')) (chartPointHomLift F cW yW (s ≫ s')) :=
    chartPointHomLift_isHomLift F cW yW (s ≫ s')
  haveI h2 : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F)
      (chartOverHomMap cW (s ≫ s'))
      (chartPointHomLift F cW yW s ≫ chartPointHomLift F cW yW s') := by
    rw [hg]
    exact IsHomLift.comp (p := Pseudofunctor.CoGrothendieck.forget F)
      (f := chartOverHomMap cW s) (g := chartOverHomMap cW s')
      (φ := chartPointHomLift F cW yW s) (ψ := chartPointHomLift F cW yW s')
  haveI := chartPointPullbackMap_isStronglyCartesian F cW yW t''
  exact Functor.IsStronglyCartesian.ext (p := Pseudofunctor.CoGrothendieck.forget F)
    (f := chartPointMap cW t'') (φ := chartPointPullbackMap F cW yW t'')
    (g := chartOverHomMap cW (s ≫ s')) (ψ := chartPointHomLift F cW yW (s ≫ s'))
    (ψ' := chartPointHomLift F cW yW s ≫ chartPointHomLift F cW yW s')
    (by rw [chartPointHomLift_comp F cW yW, Category.assoc,
      chartPointHomLift_comp F cW yW s', chartPointHomLift_comp F cW yW s])

set_option backward.isDefEq.respectTransparency false in
/-- The chart-point functor: schemes over `W` map to schemes over the chart point,
sending `t` to the slice over the fiber object pulled back along `t`.
It is written as an `abbrev` so that its object and morphism formulas are transparent
definitional reductions for the total-functor comparisons. -/
noncomputable abbrev chartPointFunctor :
    Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)) where
  obj t := Over.mk (AsSmall.up.map (chartPointPullbackMap F cW yW t))
  map {t t'} s := Over.homMk (AsSmall.up.map (chartPointHomLift F cW yW s)) (by
    simp only [Over.mk_hom]
    rw [← AsSmall.up.map_comp, chartPointHomLift_comp])
  map_id t := by
    apply CategoryTheory.Comma.hom_ext
    · calc (AsSmall.up).map (chartPointHomLift F cW yW (𝟙 t))
          = (AsSmall.up).map (𝟙 (chartPointPullback F cW yW t)) :=
            congrArg _ (chartPointHomLift_id F cW yW t)
        _ = 𝟙 _ := (AsSmall.up).map_id _
    · exact Subsingleton.elim _ _
  map_comp {t t' t''} s s' := by
    apply CategoryTheory.Comma.hom_ext
    · calc (AsSmall.up).map (chartPointHomLift F cW yW (s ≫ s'))
          = (AsSmall.up).map
              (chartPointHomLift F cW yW s ≫ chartPointHomLift F cW yW s') :=
            congrArg _ (chartPointHomLift_comp_hom F cW yW s s')
        _ = (AsSmall.up).map (chartPointHomLift F cW yW s) ≫
            (AsSmall.up).map (chartPointHomLift F cW yW s') :=
          (AsSmall.up).map_comp _ _
    · exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- On objects, the chart-point functor sends `t` to the slice over the universe-lifted
pullback map of the chart point along `t`. -/
theorem chartPointFunctor_obj (t : Over W) :
    (chartPointFunctor F cW yW).obj t =
      Over.mk (AsSmall.up.map (chartPointPullbackMap F cW yW t)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- On morphisms, the chart-point functor sends `s : t ⟶ t'` to the slice morphism induced by
the universe lift of the comparison map between the pullbacks of the chart point. -/
theorem chartPointFunctor_map {t t' : Over W} (s : t ⟶ t') :
    (chartPointFunctor F cW yW).map s =
      Over.homMk (AsSmall.up.map (chartPointHomLift F cW yW s))
        (by
          simp only [Over.mk_hom]
          rw [← AsSmall.up.map_comp, chartPointHomLift_comp]) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart-point functor followed by the forgetful functor to the universe-lifted total
category and `AsSmall.down` sends `t` to the pullback object of the chart point. -/
@[simp] theorem chartPointFunctor_forget_down_obj (t : Over W) :
    AsSmall.down.obj ((Over.forget (AsSmall.up.obj (chartPointObj F cW yW))).obj
      ((chartPointFunctor F cW yW).obj t)) = chartPointPullback F cW yW t := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart-point functor followed by the forgetful functor to the universe-lifted total
category and `AsSmall.down` sends `s : t ⟶ t'` to the comparison map of the chart point. -/
@[simp] theorem chartPointFunctor_forget_down_map {t t' : Over W} (s : t ⟶ t') :
    AsSmall.down.map ((Over.forget (AsSmall.up.obj (chartPointObj F cW yW))).map
      ((chartPointFunctor F cW yW).map s)) = chartPointHomLift F cW yW s := rfl

end ChartPoint

end HodgeAtoms.Stack
