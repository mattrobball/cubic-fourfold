module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- Evaluation at a stable pair sends an equivariant Chow class to its component family
value at that pair. -/
theorem equivariantChowEval_apply (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    (x : EquivariantChowGroup X i) :
    equivariantChowEval X i hX a x = x.val a := by
  rfl

end HodgeAtoms.Stack
