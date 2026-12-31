module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Hironaka.Scheme.Defs
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- An algebraic surface over a field is an integral scheme of Krull dimension two,
separated and of finite type over that field. -/
@[blueprint "change.e26d1e92bc7cae016e79a7ae"]
def AlgebraicSurfaceOverField {k : Type _} [Field k]
    (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIntegral X ∧ IsSeparated f ∧ FiniteType f ∧ topologicalKrullDim X = 2

end HodgeAtoms
