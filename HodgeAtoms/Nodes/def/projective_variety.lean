module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

open CategoryTheory

@[blueprint "def.projective_variety"]
def «def.projective_variety»
    (X : AlgebraicGeometry.Scheme)
    (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ)) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ AlgebraicGeometry.IsProjective f
