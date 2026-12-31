module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.ProjectiveSpace.LinearSubst

@[expose] public section

namespace HodgeAtoms

open MvPolynomial

set_option quotPrecheck false

local notation "P[" R "]" => MvPolynomial Bool R
local notation "denominators[" R "]" =>
  Submonoid.closure {p : P[R] | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

/-- The scalar ring obtained from two equally graded independent parameters
by inverting every nonzero homogeneous polynomial. -/
abbrev HomogeneousParameterLocalization (R : Type*) [CommRing R] :=
  Localization denominators[R]


end HodgeAtoms
