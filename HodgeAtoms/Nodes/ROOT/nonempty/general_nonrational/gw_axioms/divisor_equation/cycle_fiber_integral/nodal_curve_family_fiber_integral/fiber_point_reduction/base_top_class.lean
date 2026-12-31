module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.base_top_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.base_top_class.cycle_class
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms.Stack

/-- Top-degree cohomology of a smooth complex projective variety is the line spanned by a class
pairing to `1` against the fundamental class. -/
@[blueprint "nodal_curve_base_top_class"]
theorem nodalCurve_baseTopClass
    (d : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))] :
    ∃ θ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d),
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) θ
          (projectiveCycleClass T (d : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) = 1 ∧
        ∀ γ : (TopCat.of (ComplexPoint T)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (2 * d),
          γ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) (2 * d) γ
              (projectiveCycleClass T (d : ℤ)
                ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
              (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T.left) (d : ℤ)))) • θ := by
  rw [nodalCurve_baseTopClass_cycleClass d T]
  exact nodalCurve_baseTopClass_fundamental d T

end HodgeAtoms.Stack
