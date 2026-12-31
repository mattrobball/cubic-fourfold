module
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value
import all HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value
public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- `primitiveFormIntegral` is the integral over `X(ℂ)` with the complex orientation of the
real part of `α ∧ α`. -/
theorem primitiveFormIntegral_eq_integralTopForm
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    [AlgebraicGeometry.Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.IsIntegral («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left]
    (α : letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) := TauCeti.ComplexManifold.isManifold_real; (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1 (2 + 2))
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)] :
    primitiveFormIntegral F hF hhom α =
      TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).reindex
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp)))
        (fun y => Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ))
            (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1
            (2 + 2) (2 + 2) α.1 α.1).1 y)) := by
  unfold primitiveFormIntegral
  rfl

end
