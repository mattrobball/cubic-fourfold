module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface

@[expose] public section

@[blueprint "def.cubic_fourfold"]
noncomputable def «def.cubic_fourfold»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :=
  ( «def.parameter_space_of_cubics»,
    (⟨(«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1, hSmooth⟩ :
      {Y : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) //
        AlgebraicGeometry.Smooth Y.hom}) )
