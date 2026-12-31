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

/-- Every map to the equivariant point is isomorphic to the chosen structure map. -/
theorem equivariantChowToPoint_iso {r : ℕ} (X : AffineEquivariantDMStack k r)
    (g : X.action.action ⟶ (equivariantChowPoint (k := k) r).action.action) :
    Nonempty (g ≅ equivariantChowToPoint X) := by
  obtain ⟨e⟩ := Classical.choose_spec
    ((Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).2.2 X) g
  exact ⟨e.symm⟩

end HodgeAtoms.Stack
