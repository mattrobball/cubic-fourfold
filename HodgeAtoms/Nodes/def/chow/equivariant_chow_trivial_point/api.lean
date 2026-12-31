module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)

/-- The action of the chosen equivariant base point is the trivial action on the
spectrum of the base field. -/
theorem equivariantChowPoint_action (r : ℕ) :
    letI : ModObj (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) Point :=
      ModObj.trivialAction _ Point
    (equivariantChowPoint (k := k) r).action.action =
      (schemeActionPoints (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Point ⋙
        discreteCat.{u, u + 1}).toPseudofunctor' :=
  (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).2.1

end HodgeAtoms.Stack
