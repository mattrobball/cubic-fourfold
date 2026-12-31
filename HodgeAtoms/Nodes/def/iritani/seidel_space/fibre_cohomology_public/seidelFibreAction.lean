module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The action of `T × ℂˣ` on a space with a `T`-action through the fibre character: `k = 0` gives
the fibre of a Seidel fibration over `[1,0]`, and `k` gives the fibre over `[0,1]` of the Seidel
fibration of the cocharacter `k`. -/
abbrev seidelFibreAction : MulAction (Bool → ℂˣ) Y := MulAction.compHom Y (seidelFibreCharacter k)








end

section





end

end HodgeAtoms
