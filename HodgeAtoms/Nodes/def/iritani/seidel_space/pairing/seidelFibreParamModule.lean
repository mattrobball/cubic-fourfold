module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import Mathlib.Algebra.Module.RingHom

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Seidel fibre cohomology is a module over the polynomial ring in the two equivariant
parameters, through the parameter homomorphism valued in the center of the cohomology
algebra. -/
@[instance_reducible]
def seidelFibreParamModule : Module (MvPolynomial Bool ℂ) (SeidelFibreCohomology k Y) :=
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  Module.compHom (SeidelFibreCohomology k Y)
    ((Subalgebra.center ℂ (SeidelFibreCohomology k Y)).val.toRingHom.comp
      (torusBorelParameterHom Bool Y).toRingHom)

end HodgeAtoms
