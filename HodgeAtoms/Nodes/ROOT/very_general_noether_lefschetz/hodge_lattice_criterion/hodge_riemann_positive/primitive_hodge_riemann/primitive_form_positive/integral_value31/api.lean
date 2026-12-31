module
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value31
import all HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value31
public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- `primitiveFormIntegral31` is the integral over `X(ℂ)` with the complex orientation of the
real part of `α ∧ ψ`. -/
theorem primitiveFormIntegral31_eq_integralTopForm
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    [AlgebraicGeometry.Smooth («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.SmoothOfRelativeDimension 4 («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom]
    [AlgebraicGeometry.IsIntegral («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left]
    (α : letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) := TauCeti.ComplexManifold.isManifold_real; (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1 (3 + 1))
    (ψ : letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) := TauCeti.ComplexManifold.isManifold_real; (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1 (3 + 1))
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)] :
    primitiveFormIntegral31 F hF hhom α ψ =
      TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
          (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).reindex
          (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (3 + 1) + (3 + 1) by simp)))
        (fun y => Complex.reCLM.compContinuousAlternatingMap
          (((HodgeAtoms.wedgeAlgebra (𝓘(ℝ, Fin 4 → ℂ))
            (AlgebraicGeometry.ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)).1
            (3 + 1) (3 + 1) α.1 ψ.1).1 y)) := by
  unfold primitiveFormIntegral31
  rfl

end
