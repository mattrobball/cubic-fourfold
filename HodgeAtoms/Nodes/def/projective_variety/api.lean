module

public import HodgeAtoms.Nodes.«def».projective_variety
import all HodgeAtoms.Nodes.«def».projective_variety

public section

open AlgebraicGeometry CategoryTheory

/-- The structure morphism of a projective variety is projective. -/
theorem projective_variety_isProjective (X : Scheme)
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (h : «def.projective_variety» X f) :
    IsProjective f := h.2
