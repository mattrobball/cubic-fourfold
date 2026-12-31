module

public import Mathlib.Algebra.Group.Monoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion

public section

open scoped TensorProduct

namespace HodgeAtoms

open QRR

variable {Γ J : Type} [AddCommMonoid Γ] {degx : J → ℤ}

/-- An algebra homomorphism from the tensor-product presentation of `EulerPoly Γ degx`, viewed
as a homomorphism from `EulerPoly Γ degx` itself. In this module the two types are definitionally
equal, so the transported map is the same function; the bundled equation says how it evaluates on
casts of tensor elements. -/
noncomputable def eulerPolyHomOfTensorAlgHom {C : Type} [Semiring C] [Algebra ℂ C]
    (f : (AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) →ₐ[ℂ] C) :
    { Θ : EulerPoly Γ degx →ₐ[ℂ] C //
      ∀ x : AddMonoidAlgebra ℂ (ℤ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx,
        Θ (cast ((EulerPoly_def Γ degx).symm) x) = f x } :=
  ⟨f, fun _ => rfl⟩

end HodgeAtoms
