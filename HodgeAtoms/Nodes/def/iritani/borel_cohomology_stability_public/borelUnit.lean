module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.Topology.VectorBundle.Thom.Connectivity
import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

section StabilityHelpers

universe w







attribute [local instance high] SubMulAction.mulAction




/-- The unit attached to a nonzero element of a group with zero (and `1` at zero). -/
def borelUnit {G : Type*} [GroupWithZero G] (z : G) : Gˣ := by
  classical
  exact if h : z ≠ 0 then Units.mk0 z h else 1












end StabilityHelpers


end HodgeAtoms
