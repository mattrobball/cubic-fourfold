module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]


/-- The left unit law of the Tau Ceti cup product with coefficients in `k`, in the graded
monoid. -/
theorem singularCup_one_gradedMonoid_mk {n : ℕ}
    (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    GradedMonoid.mk (A := fun n : ℕ ↦
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) (0 + n)
      (X.singularCup k (λ_ _).inv (λ_ _).hom 0 n (0 + n) rfl
        ((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _))) a) = GradedMonoid.mk n a := by
  refine (singularCup_gradedMonoid_mk X k (zero_add n) _ a).symm.trans ?_
  exact congrArg (GradedMonoid.mk n)
    (TopCat.singularCup_constSingularCocycle_left X k (e := 𝟙 _) (η := 𝟙 _) (by simp)
      (by simp) (zero_add n) a)







end

end HodgeAtoms
