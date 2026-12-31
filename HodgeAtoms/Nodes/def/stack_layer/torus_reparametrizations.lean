module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace HodgeAtoms

/-- The group scheme is isomorphic to a split torus over its base. -/
def IsSplitTorusOver {S : Scheme.{u}} (T : Grp (Over S)) : Prop :=
  ∃ (ι : Type u) (h : Finite ι), Nonempty (T ≅ @splitTorusOver S ι h)







end HodgeAtoms
