module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.SmoothIntersectionProductMixed

public section

open AlgebraicGeometry CategoryTheory Stacks.Chow

namespace HodgeAtoms

theorem trrChow_gysin_congr {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ (fieldChowSituation k).S} [Smooth sX]
    {sY sY' : Y ⟶ (fieldChowSituation k).S} [Smooth sY] [Smooth sY']
    {f f' : X ⟶ Y} [LocallyOfFiniteType f] [LocallyOfFiniteType f'] {i : ℤ}
    (hs : sY = sY') (h : f = f') (hf : f ≫ sY = sX) (hf' : f' ≫ sY' = sX)
    {x : codimensionChowGroup k sY i} {y : codimensionChowGroup k sY' i} (hxy : HEq x y) :
    codimensionGysin sX sY hf i x = codimensionGysin sX sY' hf' i y := by
  subst sY' f'
  cases hxy
  rfl

end HodgeAtoms
