module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1

public section

namespace HodgeAtoms

/-- Compute the linear-dual coefficient map by transport through the Betti comparisons. -/
theorem integralToRationalCohomology_apply (X : TopCat.{0}) (n : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ X n) :
    integralToRationalCohomology X n a =
      (cochainModelComparison ℚ X n).inv.hom
        ((integralCoefficientMap X n).hom ((cochainModelComparison ℤ X n).hom a)) := by
  rfl

end HodgeAtoms
