module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_fiber_ambient_surface_classes
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_le_cycle_image
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.cycle_le_hyperplane_square
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Let `b = [F]` be a complex point of the smooth-cubic parameter scheme. If the surface
cycle-class image on the fiber `X_b` lies in the line of the hyperplane square and `X_b` is
birational to `ℙ⁴`, then the rational degree-four Hodge classes of `V(F)` lie in that line. -/
@[blueprint "cubic_hodge_line_of_ambient"]
theorem cubicHodgeLine_of_ambient_of_birational
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (_hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι))
    (_ambient : cubicFiberHasOnlyAmbientSurfaceClasses b)
    (_hbir : Scheme.BirationalOver (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)
      (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :
    cubicHodgeClassesInHyperplaneSquareLine F hF hhom hsmooth := by
  have h1 := cubicHodge_le_cycle_image F hF hhom hsmooth b _hb _hbir
  have h2 := cubicCycle_le_hyperplane_square F hF hhom hsmooth b _hb _ambient
  exact le_trans h1 h2

end HodgeAtoms
