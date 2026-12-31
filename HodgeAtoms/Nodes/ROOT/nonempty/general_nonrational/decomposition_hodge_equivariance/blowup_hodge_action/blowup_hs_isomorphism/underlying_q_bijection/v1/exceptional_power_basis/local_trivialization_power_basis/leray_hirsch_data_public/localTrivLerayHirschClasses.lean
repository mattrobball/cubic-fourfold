module


import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms


/-- The Leray–Hirsch classes on the total space: in even degree `2 * a` with `a < r` the unit
class for `a = 0` and the transported `a`-th power of `p` for `a ≥ 1`, as classes of Tau Ceti
singular cohomology. -/
noncomputable def localTrivLerayHirschClasses (TD : TopCat.{0}) (p : Cohomology ℚ TD 2) (r : ℕ) :
    ∀ (d : ℕ) (_i : {a : Fin r // d = 2 * a.val}),
      TD.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) d :=
  fun d i => by
    obtain ⟨a, ha⟩ := i
    subst ha
    exact (singularCohomologyCupPower TD ((cochainModelComparison ℚ TD 2).hom p)).1 a.val

end HodgeAtoms
