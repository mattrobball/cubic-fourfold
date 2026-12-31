module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Isomorphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u


/-- Transport a rational Chow class along an equality of degrees. -/
def rationalChowReindex {X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}} {m n : ℤ}
    (h : m = n) : rationalChowGroup X m →ₗ[ℚ] rationalChowGroup X n :=
  (LinearEquiv.cast (R := ℚ) (M := rationalChowGroup X) h).toLinearMap


end HodgeAtoms.Stack
