module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class

public section

open AlgebraicTopology

namespace HodgeAtoms

/-- Integral class of projective space in the chart convention. Each complex coordinate
contributes a minus sign relative to Tau Ceti's homological orientation. -/
@[blueprint "projective_chart_fundamental_class"]
noncomputable def projectiveChartFundamentalClass (d : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Projectivization ℂ (Fin (d + 1) → ℂ))) :=
  (-1 : ℤ) ^ d • projectiveComplexFundamentalClass d

end HodgeAtoms
