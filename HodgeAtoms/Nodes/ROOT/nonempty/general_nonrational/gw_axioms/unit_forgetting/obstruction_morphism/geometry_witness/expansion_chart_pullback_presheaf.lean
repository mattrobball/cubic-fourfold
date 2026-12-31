module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A chart of a presheaf refined along a fibre product of schemes is again a chart:
if `p : yoneda.obj Z ⟶ W` and `w : W ⟶ yoneda.obj S` form a pullback square over
`yoneda.map f`, and `g : T ⟶ U` with `g ≫ f = b`, then the square refined to
`pullback q g` along `yoneda.map (pullback.fst q g)` and `yoneda.map (pullback.snd q g)`
is a pullback over `yoneda.map b`. -/
theorem expansion_chart_pullback_presheaf {Z U T S : Scheme.{u}}
    (q : Z ⟶ U) (f : U ⟶ S) (g : T ⟶ U) (b : T ⟶ S) (hg : g ≫ f = b)
    (W : Scheme.{u}ᵒᵖ ⥤ Type u)
    (p : yoneda.obj Z ⟶ W) (w : W ⟶ yoneda.obj S)
    (hp : IsPullback p (yoneda.map q) w (yoneda.map f)) :
    IsPullback (yoneda.map (pullback.fst q g) ≫ p) (yoneda.map (pullback.snd q g)) w
      (yoneda.map b) := by
  have h1 : IsPullback (yoneda.map (pullback.fst q g)) (yoneda.map (pullback.snd q g))
      (yoneda.map q) (yoneda.map g) :=
    (IsPullback.of_hasPullback q g).map yoneda
  have h2 := IsPullback.paste_horiz h1 hp
  rwa [← Functor.map_comp, hg] at h2

end HodgeAtoms.Stack

