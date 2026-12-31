module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.Stack

universe u

/-- Include a single Chow degree in total homology and extend scalars at the characters. -/
@[blueprint "localized_homogeneous_chow_class"]
def localizedHomogeneousChowClass {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (v : ℤ) (x : EquivariantChowGroup X v) :
    LocalizedEquivariantChow X :=
  LocalizedEquivariantChow.tmul X 1
    (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v x)

end HodgeAtoms.Stack
