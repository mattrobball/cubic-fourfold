module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- The action of the one-coordinate torus `(ℂˣ)^Unit` given by an action of `ℂˣ`. -/
abbrev unitTorusAction (Z : Type) [MulAction ℂˣ Z] : MulAction (Unit → ℂˣ) Z :=
  MulAction.compHom Z (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())



section



end





end HodgeAtoms
