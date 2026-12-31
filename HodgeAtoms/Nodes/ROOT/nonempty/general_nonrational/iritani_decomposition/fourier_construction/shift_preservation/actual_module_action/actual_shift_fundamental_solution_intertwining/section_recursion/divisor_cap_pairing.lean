module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_class_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_class_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory
open scoped TensorProduct Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H[" T "," n "]" => ↥((T : TopCat.{0}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
local notation "part(" X "," k "," x ")" => DirectSum.component ℚ ℕ (fun r => H[TopCat.of (ComplexPoint X), r]) k x
/-- The rational image of the first Chern class of a line bundle. -/
local notation "c1(" X "," n "," L ")" => ModuleCat.Hom.hom (integralCoefficientMap (TopCat.of (ComplexPoint X)) 2)
  (ModuleCat.Hom.hom (Iso.hom (cochainModelComparison ℤ (TopCat.of (ComplexPoint X)) 2))
    (algebraicLineBundleFirstChernClass X n L))

/-- The passage from integral to rational cohomology in degree two commutes with pullback. -/
theorem singularCohomologyMap_integralCoefficientMap_two {A B : TopCat.{0}} (g : A ⟶ B)
    (a : AlgebraicTopology.Singular.Cohomology ℤ B 2) (b : AlgebraicTopology.Singular.Cohomology ℤ A 2)
    (h : AlgebraicTopology.Singular.cohomologyMap ℤ 2 g a = b) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) g 2).hom
        ((integralCoefficientMap B 2).hom ((cochainModelComparison ℤ B 2).hom a)) =
      (integralCoefficientMap A 2).hom ((cochainModelComparison ℤ A 2).hom b) := by
  rw [← h]
  exact (integralCoefficientMap_cochainModelComparison_natural 2 g a).symm

/-- The pullback of the rational first Chern class of a line bundle is that of the pullback bundle, in the total
cohomology ring. -/
theorem ordinaryCohomologyPullback_firstChern (Q P : Over S₀) (n e : ℕ)
    [SmoothOfRelativeDimension n Q.hom] [SmoothOfRelativeDimension e P.hom]
    [T2Space (ComplexPoint P)] [SecondCountableTopology (ComplexPoint P)]
    [T2Space (ComplexPoint Q)] [SecondCountableTopology (ComplexPoint Q)]
    (r : P ⟶ Q) (L : InvertibleSheaf Q.left) :
    ordinaryCohomologyPullback ℚ (complexAnalytification.map r).hom
        (DirectSum.of (fun r => H[TopCat.of (ComplexPoint Q), r]) 2 c1(Q, n, L)) =
      DirectSum.of (fun r => H[TopCat.of (ComplexPoint P), r]) 2
        c1(P, e, ((InvertibleSheaf.pullback r.left).obj L)) := by
  refine (Stack.ordinaryCohomologyPullback_lof ℚ (complexAnalytification.map r) 2 _).trans ?_
  refine congrArg (DirectSum.of (fun r => H[TopCat.of (ComplexPoint P), r]) 2) ?_
  exact singularCohomologyMap_integralCoefficientMap_two (complexAnalytification.map r) _ _
    (algebraicLineBundleFirstChernClass_pullback P Q e n r L)

/-- The value of the product of the pullback of the first Chern class of `L` and `w` on a homology class is the value
of `w` on the cap product of that class with the first Chern class of the pullback of `L`. -/
theorem mixedKroneckerPairing_pullback_firstChern (Q P : Over S₀) (n e d : ℕ)
    [SmoothOfRelativeDimension n Q.hom] [SmoothOfRelativeDimension e P.hom]
    [T2Space (ComplexPoint P)] [SecondCountableTopology (ComplexPoint P)]
    [T2Space (ComplexPoint Q)] [SecondCountableTopology (ComplexPoint Q)]
    (r : P ⟶ Q) (L : InvertibleSheaf Q.left) (w : OrdinaryCohomologyRing (ComplexPoint P) ℚ)
    (z : Homology ℚ (TopCat.of (ComplexPoint P)) (2 * (d + 1))) :
    mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint P)) (2 * (d + 1))
        part(P, (2 * (d + 1)), ((show OrdinaryCohomologyRing (ComplexPoint P) ℚ from
          ordinaryCohomologyPullback ℚ (complexAnalytification.map r).hom
            (DirectSum.of (fun r => H[TopCat.of (ComplexPoint Q), r]) 2 c1(Q, n, L))) * w)) z =
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint P)) (2 * d) part(P, (2 * d), w)
        (rationalCapTwo _ d (algebraicLineBundleFirstChernClass P e ((InvertibleSheaf.pullback r.left).obj L)) z) := by
  rw [ordinaryCohomologyPullback_firstChern Q P n e r L]
  exact (congrArg (fun x => mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint P)) (2 * (d + 1)) x z)
    (component_of_two_mul (TopCat.of (ComplexPoint P)) _ w (2 * d) (2 * (d + 1)) (by omega))).trans
    (mixedKroneckerPairing_cup_rationalCapTwo _ d _ _ z)

end HodgeAtoms
