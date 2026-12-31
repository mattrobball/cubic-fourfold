module

public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The underlying cubic hypersurface scheme is the Proj of the homogeneous quotient. -/
theorem cubicHypersurface_left_eq_proj
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    (hI : I.toIdeal = Ideal.span {F}) :
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left =
      Proj I.quotientGrading := by
  rcases I with ⟨I, h⟩
  change I = Ideal.span {F} at hI
  subst I
  rfl

/-- The structure morphism is the quotient immersion followed by the ambient map to the base. -/
theorem cubicHypersurface_structureMap_eq
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom =
      (scheme_hypersurface_subscheme (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) F 3 hhom).ι ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := by
  rfl

/-- The smoothness component of `cubic_hypersurface` is smoothness of its structure
morphism. -/
theorem cubicHypersurface_smooth_iff
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2 ↔
      Smooth ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom :=
  Iff.rfl

end HodgeAtoms
