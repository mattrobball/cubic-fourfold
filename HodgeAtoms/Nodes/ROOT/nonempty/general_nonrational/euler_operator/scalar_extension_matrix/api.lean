module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- `N` is a scalar extension matrix of `κ` on the family `v` exactly when
`κ (v j ⊗ 1) = ∑ l, v l ⊗ N l j` for every `j`. -/
theorem isScalarExtensionMatrix_iff {k X C J : Type*} [CommSemiring k] [AddCommMonoid X]
    [Module k X] [Semiring C] [Module k C] [Fintype J]
    (κ : X ⊗[k] C → X ⊗[k] C) (v : J → X) (N : Matrix J J C) :
    IsScalarExtensionMatrix κ v N ↔
      ∀ j, κ (v j ⊗ₜ[k] (1 : C)) = ∑ l, v l ⊗ₜ[k] N l j := by
  rw [IsScalarExtensionMatrix.eq_def]

end HodgeAtoms
