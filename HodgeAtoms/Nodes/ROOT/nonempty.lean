module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- There exists a smooth complex cubic hypersurface in projective five-space
which is not birational over the complex numbers to projective four-space. -/
@[blueprint "ROOT.nonempty"]
theorem existsNonrationalCubicFourfold :
    ∃ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2),
      ¬ Scheme.BirationalOver ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom
        (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) := by
  obtain ⟨F, hF, hhom, hsmooth, hgeneral⟩ := existsNoetherLefschetzGeneralCubic
  exact ⟨F, hF, hhom, hsmooth, generalNonrational F hF hhom hsmooth hgeneral⟩

end HodgeAtoms
