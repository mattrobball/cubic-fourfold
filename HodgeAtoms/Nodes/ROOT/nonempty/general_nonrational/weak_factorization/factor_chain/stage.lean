module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A stage of a factorization starting at `X` over a base scheme `S`: a variety over `S`
that is integral, proper over `S` and smooth over `S`, a marked open subset of it, and a
partial isomorphism from `X` to it. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.stage"]
structure FactorStage (S : Scheme) (X : Over S) where
  /-- The variety of this stage. -/
  obj : Over S
  integral : IsIntegral obj.left
  proper : IsProper obj.hom
  smooth : Smooth obj.hom
  /-- The marked open subset. -/
  marked : obj.left.Opens
  /-- The partial isomorphism from the start of the factorization. -/
  fromBase : X.left.PartialIso obj.left

end HodgeAtoms
