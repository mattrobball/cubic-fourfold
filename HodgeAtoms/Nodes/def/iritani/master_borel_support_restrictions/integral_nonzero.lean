module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective

public section

open CategoryTheory

namespace HodgeAtoms

/-- If an integral class survives rationalization, its complex image is nonzero. -/
theorem complexIntegralClass_ne_zero_of_rational (Y : TopCat.{0}) (k : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ Y k)
    (ha : integralToRationalCohomology Y k a ≠ 0) :
    complexIntegralClass Y k a ≠ 0 := by
  let e (K : Type) [Field K] := (HomologicalComplex.homologyFunctor (ModuleCat.{0} K)
    (ComplexShape.up ℕ) k).mapIso (singularCochainULiftIso K Y).1
  intro h
  rw [complexIntegralClass_eq, (rationalToComplexBettiCoefficients Y).2.2.1 k] at h
  apply ha
  rw [integralToRationalCohomology_apply]
  suffices hz : (integralCoefficientMap Y k).hom ((cochainModelComparison ℤ Y k).hom a) = 0 by
    rw [hz]
    exact map_zero _
  apply (e ℚ).symm.toLinearEquiv.injective
  refine Eq.trans ?_ (map_zero _).symm
  apply singularCoefficientChange_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective Y k
  refine Eq.trans ?_ (map_zero _).symm
  apply (e ℂ).toLinearEquiv.injective
  refine Eq.trans ?_ (map_zero _).symm
  exact h

end HodgeAtoms
