module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_ratequiv
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Topology.LocallyFinsupp

/-! # The Chow group of a stack

For a stack in groupoids `X` over schemes and an integer `n`, the integral Chow group
`CH_n(X) = Z_n(X) / R_n(X)` of `n`-cycles modulo rational equivalence (Vistoli 1989, section 3,
with integer coefficients; for schemes Stacks Project, tag 02RV, and TauCeti's `Chow.ChowGroup`).
Meant for Deligne–Mumford stacks locally of finite type over a field; the definition needs no
hypothesis.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Chow group `CH_n(X) = Z_n(X) / R_n(X)` of `n`-cycles on a stack `X` modulo the subgroup
of cycles rationally equivalent to zero. -/
@[blueprint "def.chow.stack_chow_group"]
def ChowGroup (X : StackInGroupoids.{u}) (n : ℤ) : Type (u + 1) :=
  cyclesOfDimension X n ⧸ RatEquiv X n

end HodgeAtoms.Stack
