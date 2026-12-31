module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api

public noncomputable section

namespace HodgeAtoms

/-- The parameter shift sends the equivariant parameter `λ` to `λ - k z`. -/
theorem seidelParameterShift_X_true (k : ℤ) :
    seidelParameterShift k (MvPolynomial.X true) =
      MvPolynomial.X true - MvPolynomial.C (k : ℂ) * MvPolynomial.X false := by
  simp [seidelParameterShift]

/-- The parameter shift fixes scalar constants. -/
theorem seidelParameterShift_C (k : ℤ) (c : ℂ) :
    seidelParameterShift k (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [seidelParameterShift]

/-- The parameter shift fixes the loop parameter `z`. -/
theorem seidelParameterShift_X_false (k : ℤ) :
    seidelParameterShift k (MvPolynomial.X false) = MvPolynomial.X false := by
  simp [seidelParameterShift]

end HodgeAtoms
