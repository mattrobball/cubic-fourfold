module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.real_signature.finrank_rational

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The middle cohomology of a smooth cubic fourfold with complex coefficients has dimension
`23`. -/
@[blueprint "nl_middle_dimension"]
theorem finrank_middleCohomology :
    Module.finrank ℂ ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 4) = 23 :=
  (singularCohomology_finrank_rat_eq_complex F.Points (E := Fin 4 → ℂ) 4).symm.trans
    (ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.real_signature.finrank_rational
      F.form F.ne_zero F.mem_homogeneous F.smooth)

/-- The middle cohomology of a smooth cubic fourfold with complex coefficients is finite
dimensional. -/
theorem finiteDimensional_middleCohomology :
    FiniteDimensional ℂ ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 4) :=
  Module.finite_of_finrank_pos (by rw [F.finrank_middleCohomology]; decide)

end HodgeAtoms.SmoothCubicEquation
