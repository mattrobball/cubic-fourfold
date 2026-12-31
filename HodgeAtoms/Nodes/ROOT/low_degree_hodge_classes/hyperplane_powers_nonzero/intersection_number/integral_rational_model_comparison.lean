module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
open AlgebraicTopology.Singular

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The two integral-to-rational coefficient maps on singular cohomology agree: applying
`integralToRationalCohomology` and then passing to Tau Ceti's rational cochain model equals
passing to Tau Ceti's integral cochain model and then applying `integralCoefficientMap`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison"]
theorem integralRationalModelComparison (S : TopCat.{0}) (n : ℕ) (a : Cohomology ℤ S n) :
    (cochainModelComparison ℚ S n).hom (integralToRationalCohomology S n a) =
      (integralCoefficientMap S n).hom ((cochainModelComparison ℤ S n).hom a) := by
  rw [integralToRationalCohomology_apply]
  exact ModuleCat.hom_inv_apply (cochainModelComparison ℚ S n) _

end HodgeAtoms
