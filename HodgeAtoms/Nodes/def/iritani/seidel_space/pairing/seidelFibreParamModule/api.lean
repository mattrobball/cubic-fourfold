module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibreParamModule
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibreParamModule

public noncomputable section

namespace HodgeAtoms

/-- The polynomial-module scalar action on Seidel fibre cohomology is multiplication by the
value of the torus parameter homomorphism. -/
theorem seidelFibreParamModule_smul (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (f : MvPolynomial Bool ℂ)
    (x : SeidelFibreCohomology k Y) :
    letI := seidelFibreParamModule k Y
    f • x = (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
      (seidelFibreAction_continuousSMul k Y) f).val * x := by
  rfl

end HodgeAtoms
