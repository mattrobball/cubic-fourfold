module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers

public section

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti

namespace HodgeAtoms

/-- The rational image of an integral class of degree two capped with rational homology. -/
noncomputable def rationalCapTwo (X : TopCat.{0}) (m : ℕ) (c : Singular.Cohomology ℤ X 2) :
    Singular.Homology ℚ X (2 * (m + 1)) →ₗ[ℚ] Singular.Homology ℚ X (2 * m) :=
  (X.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
    2 (2 * m) (2 * (m + 1)) (by omega)
    ((integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c))).hom

/-- The defining formula of `rationalCapTwo`. -/
theorem rationalCapTwo_apply (X : TopCat.{0}) (m : ℕ) (c : Singular.Cohomology ℤ X 2)
    (z : Singular.Homology ℚ X (2 * (m + 1))) :
    rationalCapTwo X m c z =
      X.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        2 (2 * m) (2 * (m + 1)) (by omega)
        ((integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c)) z :=
  (rfl)

/-- Capping is additive in the integral class. -/
theorem rationalCapTwo_add (X : TopCat.{0}) (m : ℕ) (c c' : Singular.Cohomology ℤ X 2)
    (z : Singular.Homology ℚ X (2 * (m + 1))) :
    rationalCapTwo X m (c + c') z = rationalCapTwo X m c z + rationalCapTwo X m c' z := by
  have h : (integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom (c + c')) =
      (integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c) +
        (integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c') := by
    rw [map_add, map_add]
  rw [rationalCapTwo_apply, rationalCapTwo_apply, rationalCapTwo_apply, h]
  exact congrArg (fun k => k.hom z)
    (LinearMap.map_add (X.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
      2 (2 * m) (2 * (m + 1)) (by omega)) _ _)

/-- **Projection formula**: `f_*(f^*c ∩ z) = c ∩ f_* z`. -/
theorem homologyMap_rationalCapTwo {X Y : TopCat.{0}} (f : X ⟶ Y) (m : ℕ)
    (c : Singular.Cohomology ℤ Y 2) (z : Singular.Homology ℚ X (2 * (m + 1))) :
    Singular.homologyMap ℚ (2 * m) f
        (rationalCapTwo X m (Singular.cohomologyMap ℤ 2 f c) z) =
      rationalCapTwo Y m c (Singular.homologyMap ℚ (2 * (m + 1)) f z) := by
  have hnat := TopCat.singularCap_naturality f ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
    (λ_ (ModuleCat.of ℚ ℚ)).hom 2 (2 * m) (2 * (m + 1)) (by omega)
    ((integralCoefficientMap Y 2).hom ((cochainModelComparison ℤ Y 2).hom c))
  have hc := integralCoefficientMap_cochainModelComparison_natural 2 f c
  rw [rationalCapTwo_apply, rationalCapTwo_apply, hc]
  exact congrArg (fun k => k.hom z) hnat

end HodgeAtoms
