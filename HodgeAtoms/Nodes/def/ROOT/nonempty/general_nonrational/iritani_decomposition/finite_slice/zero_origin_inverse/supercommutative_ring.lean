module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

namespace HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

-- Realizes concept ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring.
/-- A unital ring with an internal integer grading and a parity grading whose
homogeneous multiplication obeys the Koszul sign rule. The ring carrier is
unrestricted, so this structure is not specific to complex algebras. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.supercommutative_ring"]
class SupercommutativeRing (A : Type*) [Ring A] where
  grading : ℤ × ZMod 2 → AddSubgroup A
  graded : GradedRing grading
  supercomm : ∀ {i j : ℤ × ZMod 2} {a b : A},
    a ∈ grading i → b ∈ grading j →
      a * b = if i.2 = 1 ∧ j.2 = 1 then -(b * a) else b * a

end HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
