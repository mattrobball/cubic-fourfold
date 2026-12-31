module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

theorem equivariantChowChernClass_eq_choose
    (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X) (j : ℕ) :
    equivariantChowChernClass X E j =
      Classical.choose (equivariantChowChernClass_exists X E j) := by
  rfl

end HodgeAtoms.Stack
