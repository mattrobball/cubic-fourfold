module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_gradedMonoid_mk_one

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]







/-- Scalars pass through the right unit of the Tau Ceti cup product, in the graded monoid. -/
theorem singularCup_gradedMonoid_mk_smul_one (r : k) {n : ℕ} (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    GradedMonoid.mk (A := fun n : ℕ ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) (n + 0)
      (X.singularCup k (λ_ _).inv (λ_ _).hom n 0 (n + 0) rfl a
        (r • (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _)))) = GradedMonoid.mk n (r • a) := by
  rw [map_smul]
  exact congrArg (fun x : GradedMonoid (fun n : ℕ ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↦ r • x)
    (singularCup_gradedMonoid_mk_one X k a)


end

end HodgeAtoms
