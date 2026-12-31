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




/-- Associativity of the Tau Ceti cup product with coefficients in `k`, in the graded monoid. -/
theorem singularCup_gradedMonoid_mk_assoc {p q r : ℕ}
    (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q)
    (c : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r) :
    GradedMonoid.mk (A := fun n : ℕ ↦
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) (p + q + r)
      (X.singularCup k (λ_ _).inv (λ_ _).hom (p + q) r (p + q + r) rfl
        (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) c) =
      GradedMonoid.mk (p + (q + r))
        (X.singularCup k (λ_ _).inv (λ_ _).hom p (q + r) (p + (q + r)) rfl a
          (X.singularCup k (λ_ _).inv (λ_ _).hom q r (q + r) rfl b c)) := by
  refine (singularCup_gradedMonoid_mk X k (add_assoc p q r) _ c).symm.trans ?_
  exact congrArg (GradedMonoid.mk (p + (q + r)))
    (TopCat.singularCup_assoc X k (by monoidal) (by monoidal) rfl (add_assoc p q r) rfl rfl
      a b c)





end

end HodgeAtoms
