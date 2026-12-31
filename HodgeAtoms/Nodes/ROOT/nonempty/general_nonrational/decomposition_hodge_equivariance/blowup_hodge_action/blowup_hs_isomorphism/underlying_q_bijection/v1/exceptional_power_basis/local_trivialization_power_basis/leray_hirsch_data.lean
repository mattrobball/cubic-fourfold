module


import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The positive powers of a degree-two rational cohomology class, formed by right cup product
with the class: the power of order `t + 1` is `p` cupped with itself `t` times. This is exactly
the `pPow` of the node `local_trivialization_power_basis_injective`. -/
noncomputable def localTrivRationalCohomologyPowers (T : TopCat.{0}) (p : Cohomology ℚ T 2) :
    ∀ t : ℕ, Cohomology ℚ T (2 * (t + 1)) :=
  fun t =>
    (cochainModelComparison ℚ T (2 * (t + 1))).inv
      ((singularCohomologyCupPower T ((cochainModelComparison ℚ T 2).hom p)).1 (t + 1))


end HodgeAtoms
