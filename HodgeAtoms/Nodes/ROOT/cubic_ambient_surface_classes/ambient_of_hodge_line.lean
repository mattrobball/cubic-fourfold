module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_class_ambient
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_hodge_line
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.dominant_ambient_fiber.nonambient_surface_hodge_class

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

set_option maxRecDepth 4096 in
/-- If every rational degree-four Hodge class of the cubic hypersurface of `F` is a multiple of
the hyperplane square, every surface class on the fiber over `[F]` is ambient. -/
@[blueprint "cubic_surface_class_ambient_of_hodge_line"]
theorem cubicSurfaceClassAmbient_of_hodgeLine
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2)
    (hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι))
    (hline : cubicHodgeClassesInHyperplaneSquareLine F hF hhom hsmooth) :
    cubicSurfaceClassAmbient b D := by
  by_contra hD
  obtain ⟨hHodge, hNot⟩ := nonambientCubicSurfaceHodgeClass b D hD
  exact hNot (cubicFiber_mem_span_of_hodgeLine F hF hhom hsmooth b hb hline _ hHodge)

end HodgeAtoms
