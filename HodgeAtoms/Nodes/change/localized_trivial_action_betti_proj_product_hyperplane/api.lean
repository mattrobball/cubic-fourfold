module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Underlying strong transformation of a composite over the base. -/
theorem stackComp_left {S : Scheme.{u}} {A B C : StackOver S}
    (f : StackOver.Hom A B) (g : StackOver.Hom B C) :
    (stackComp f g).left = f.left.vcomp g.left := by
  rfl

end HodgeAtoms.Stack
