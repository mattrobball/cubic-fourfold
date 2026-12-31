module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

/-- The equality of the two operations after identifying the input and output degrees
with those of the induced test. -/
def EquivariantChowTransport (Z : AffineEquivariantDMStack k s)
    (W : AffineEquivariantDMStack k r) (j p dimU : ℤ)
    (F : EquivariantChowGroup Z j ≃ₗ[ℚ] EquivariantChowGroup W (j + dimU - s + r))
    (F' : EquivariantChowGroup Z (j - p) ≃ₗ[ℚ] EquivariantChowGroup W (j - p + dimU - s + r))
    (cH : Module.End ℚ (equivariantChowTotalModule Z : Type _))
    (cT : Module.End ℚ (equivariantChowTotalModule W : Type _)) : Prop :=
  let inclH := DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i)
  let inclT := DirectSum.of (fun i : ℤ => EquivariantChowGroup W i)
  ∀ x : EquivariantChowGroup Z j, ∃ y : EquivariantChowGroup Z (j - p),
    cH ((inclH j).toFun x) = (inclH (j - p)).toFun y ∧
    cT ((inclT (j + dimU - s + r)).toFun (F.toFun x)) =
      (inclT (j - p + dimU - s + r)).toFun (F'.toFun y)

end HodgeAtoms.Stack
