module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_one_gradedMonoid_mk

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

section

variable (X : TopCat.{u}) (k : Type u) [CommRing k]






/-- Scalars pass through the left unit of the Tau Ceti cup product, in the graded monoid. -/
theorem singularCup_smul_one_gradedMonoid_mk (r : k) {n : ℕ} (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    GradedMonoid.mk (A := fun n : ℕ ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) (0 + n)
      (X.singularCup k (λ_ _).inv (λ_ _).hom 0 n (0 + n) rfl
        (r • (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ 0
          (X.constSingularCocycle k (𝟙 _))) a) = GradedMonoid.mk n (r • a) := by
  rw [LinearMap.map_smul₂]
  exact congrArg (fun x : GradedMonoid (fun n : ℕ ↦ X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↦ r • x)
    (singularCup_one_gradedMonoid_mk X k a)



end

end HodgeAtoms
