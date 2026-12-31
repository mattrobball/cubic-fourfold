module

public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
import all HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

/-- The localized class of a homogeneous Chow class is the pure tensor with one. -/
theorem localizedHomogeneousChowClass_eq (X : AffineEquivariantDMStack k r) (v : ℤ)
    (x : EquivariantChowGroup X v) :
    localizedHomogeneousChowClass X v x =
      LocalizedEquivariantChow.tmul X 1
        (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v x) := by
  rfl

end HodgeAtoms.Stack
