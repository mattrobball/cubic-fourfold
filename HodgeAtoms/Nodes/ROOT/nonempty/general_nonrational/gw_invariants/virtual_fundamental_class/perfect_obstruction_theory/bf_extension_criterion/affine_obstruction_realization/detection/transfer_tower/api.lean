module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality
import all HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.tower_epi

public section

open CategoryTheory Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Composition over the identity after removing the restrictions of scalars. -/
theorem affineObstruction_square_normalized
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A A' A'' B : Sheaf J CommRingCat.{u}}
    (f : A ⟶ B) (r : A' ⟶ B) (s : A'' ⟶ B)
    (a : A ⟶ A') (b : A' ⟶ A'') (c : A ⟶ A'')
    (ha : f ≫ 𝟙 B = a ≫ r) (hb : r ≫ 𝟙 B = b ≫ s)
    (hc : f ≫ 𝟙 B = c ≫ s) (h : a ≫ b = c) :
    let La : cotangentComplex.{u,u,u} J f ⟶ cotangentComplex.{u,u,u} J r :=
      squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 B) ha)
    let Lb : cotangentComplex.{u,u,u} J r ⟶ cotangentComplex.{u,u,u} J s :=
      squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J b (𝟙 B) hb)
    let Lc : cotangentComplex.{u,u,u} J f ⟶ cotangentComplex.{u,u,u} J s :=
      squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J c (𝟙 B) hc)
    La ≫ Lb = Lc :=
  HodgeAtoms.changeRingSquare_comp f r s a b c ha hb hc h

end HodgeAtoms.Stack
