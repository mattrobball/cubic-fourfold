module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamiliesAnyGenus

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- For a pullback-stable property of arbitrary-genus marked prestable curve families, the two
maps from the base change of `D.obj i` to that of `E.obj k`, formed using the component
isomorphisms and the descent comparison morphisms in either order, have the same projection to
`V` over the common base. -/
@[blueprint "marked_curve_descent_iso_cover_projection"]
theorem markedCurveDescentIsoCoverProjection (n : ℕ)
    {P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty} [P.IsClosedUnderMapObj]
    {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (D E : (P.fullsubcategory).DescentData f)
    (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
    (hg : g ≫ f i = q) (hh : h ≫ f k = q)
    (components : ∀ i, D.obj i ≅ E.obj i) :
    ((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
                    E.hom q g h hg hh).hom.iso.hom.1.left.hom ≫
      pullback.snd
        (E.obj k).obj.of.space.hom.hom
        (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom =
    (D.hom q g h hg hh ≫
                    (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom.1.left.hom ≫
      pullback.snd
        (E.obj k).obj.of.space.hom.hom
        (AlgSpace.ofScheme.map h.op.toLoc.as.unop).hom := by
  let φ₁ := ((P.fullsubcategory.map g.op.toLoc).toFunctor.map (components i).hom ≫
    E.hom q g h hg hh).hom.iso.hom
  let φ₂ := (D.hom q g h hg hh ≫
    (P.fullsubcategory.map h.op.toLoc).toFunctor.map (components k).hom).hom.iso.hom
  exact (congrArg InducedCategory.Hom.hom (Over.w φ₁.1)).trans
    (congrArg InducedCategory.Hom.hom (Over.w φ₂.1)).symm

end HodgeAtoms.Stack
