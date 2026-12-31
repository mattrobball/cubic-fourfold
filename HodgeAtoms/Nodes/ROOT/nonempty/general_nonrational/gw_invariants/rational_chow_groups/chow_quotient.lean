module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.Rat

/-! # Rational Chow groups of a stack

For a stack in groupoids `X` over schemes and an integer `n`, the rational Chow group
`CH_n(X)_ℚ = ℚ ⊗_ℤ CH_n(X)` (that is, `CH_n(X) ⊗_ℤ ℚ`, written with `ℚ` on the left so that it
is a `ℚ`-vector space), with `CH_n(X)` the integral Chow group of `def.chow.stack_chow_group`
(Vistoli 1989, section 3, for Deligne–Mumford stacks; Fulton, Intersection Theory, sections 1.2
and 1.3, for schemes). Since `ℚ` is flat over `ℤ`, for `X` of finite type this is the quotient of
the `ℚ`-span of the cycles by the `ℚ`-span of the principal cycles.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The rational Chow group `CH_n(X)_ℚ = ℚ ⊗_ℤ CH_n(X)` of `n`-cycles modulo rational equivalence
on a stack `X`, with rational coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient"]
abbrev rationalChowGroup (X : StackInGroupoids.{u}) (n : ℤ) : Type (u + 1) :=
  ℚ ⊗[ℤ] ChowGroup X n

end HodgeAtoms.Stack
