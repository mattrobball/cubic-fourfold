module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]

/-- Changing the target degree of a Tau Ceti cup product along an equality `p + q = n` does not
change the product as an element of the graded monoid. -/
theorem singularCup_gradedMonoid_mk {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    GradedMonoid.mk (A := fun n : ℕ ↦
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) n
        (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b) =
      GradedMonoid.mk (p + q) (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) := by
  subst h
  rfl








end

end HodgeAtoms
