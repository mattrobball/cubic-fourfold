module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_spaces_square {n : ℕ} {x y u v : (markedCurveStack.{0} n).CoGrothendieck}
    {a : x ⟶ y} {b : u ⟶ v} {i : x ⟶ u} {j : y ⟶ v}
    (h : a ≫ j = i ≫ b) (p : (contact_spaces n).obj x ⟶ (contact_spaces n).obj y)
    (hp : HEq ((contact_spaces n).map a) p) :
    p ≫ (contact_spaces n).map j = (contact_spaces n).map i ≫ (contact_spaces n).map b := by
  rw [← eq_of_heq hp, ← Functor.map_comp, h, Functor.map_comp]

end HodgeAtoms.Stack
