module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- `N` is a matrix of the self-map `κ` of `X ⊗[k] C` on the finite family `v` of vectors of
`X`: for every `j`, `κ (v j ⊗ 1) = ∑ l, v l ⊗ N l j`. -/
@[blueprint "scalar_extension_matrix"]
def IsScalarExtensionMatrix {k X C J : Type*} [CommSemiring k] [AddCommMonoid X] [Module k X]
    [Semiring C] [Module k C] [Fintype J]
    (κ : X ⊗[k] C → X ⊗[k] C) (v : J → X) (N : Matrix J J C) : Prop :=
  ∀ j, κ (v j ⊗ₜ[k] (1 : C)) = ∑ l, v l ⊗ₜ[k] N l j

end HodgeAtoms
