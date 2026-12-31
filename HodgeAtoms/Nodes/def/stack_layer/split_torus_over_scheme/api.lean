module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
import all HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The split torus over `S` is the base change of the integral split torus. -/
theorem splitTorusOver_def (S : Scheme.{u}) (ι : Type u) [Finite ι] :
    splitTorusOver S ι =
      (Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι) := by
  rfl

end HodgeAtoms
