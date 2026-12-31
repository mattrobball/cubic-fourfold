module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle
import all HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.tower_epi

public section

open CategoryTheory Stacks.CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Change of base in a tower is compatible with identifications of both
base rings over the fixed total ring. -/
theorem affineObstruction_square_paste
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A A' D D' B : Sheaf J CommRingCat.{u}}
    (f : A ⟶ B) (φ : A' ⟶ B) (g : A' ⟶ D) (r : D ⟶ B) (r' : D' ⟶ B)
    (a : A ⟶ A') (b : D' ⟶ D) (p : A ⟶ D')
    (ha : f ≫ 𝟙 B = a ≫ φ) (hb : r' ≫ 𝟙 B = b ≫ r)
    (hp : f ≫ 𝟙 B = p ≫ r') (hg : g ≫ r = φ) (h : p ≫ b = a ≫ g) :
    squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J p (𝟙 B) hp) ≫
      squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J b (𝟙 B) hb) =
    squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 B) ha) ≫
      eqToHom (congrArg (cotangentComplex.{u,u,u} J) hg.symm) ≫
      towerCotangentChangeOfBase.{u,u,u} J g r := by
  subst φ
  rw [eqToHom_refl, Category.id_comp]
  have hc : f ≫ 𝟙 B = (a ≫ g) ≫ r := ha.trans (Category.assoc _ _ _).symm
  have ht : (g ≫ r) ≫ 𝟙 B = g ≫ r := Category.comp_id _
  exact (HodgeAtoms.changeRingSquare_comp f r' r p b (a ≫ g) hp hb hc h).trans
    (HodgeAtoms.changeRingSquare_comp f (g ≫ r) r a g (a ≫ g) ha ht hc rfl).symm

end HodgeAtoms.Stack
