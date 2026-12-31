module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology

@[expose] public noncomputable section

namespace HodgeAtoms

/-- The homomorphism `(t, b) ↦ (t b^(-k), b)` of the torus `T × ℂˣ`. -/
def seidelTorusShear (k : ℤ) : (Bool → ℂˣ) →* (Bool → ℂˣ) :=
  MonoidHom.pi fun i => if i then seidelFibreCharacter k else Pi.evalMonoidHom (fun _ => ℂˣ) false











end HodgeAtoms
