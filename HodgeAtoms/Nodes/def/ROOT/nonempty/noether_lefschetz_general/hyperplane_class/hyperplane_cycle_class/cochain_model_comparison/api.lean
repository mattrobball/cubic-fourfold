module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

public section

open CategoryTheory AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- The cohomology comparison is induced by the inverse cochain comparison. -/
theorem cochainModelComparison_eq_homologyMapIso (R : Type u) [CommRing R] (T : TopCat.{u})
    (n : ℕ) :
    cochainModelComparison R T n =
      HomologicalComplex.homologyMapIso (bettiHcCochainIso R T).symm n := by
  rfl

end HodgeAtoms
