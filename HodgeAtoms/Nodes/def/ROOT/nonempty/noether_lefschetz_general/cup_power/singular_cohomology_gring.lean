module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Ring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- The graded cohomology ring `⨁ₙ Hⁿ(X; k)` of a topological space `X` with coefficients in a
commutative ring `k`, extending `singularCohomologyGSemiring` to a `DirectSum.GRing` with
degree-zero integer casts given by `ℤ`-multiples of the unit class. -/
@[blueprint "singular_cohomology_gring"]
noncomputable instance singularCohomologyGRing (X : TopCat.{u}) (k : Type u) [CommRing k] :
    DirectSum.GRing (fun n : ℕ ↦
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) where
  toGSemiring := singularCohomologyGSemiring X k
  intCast := fun z ↦ z • (X.singularCochainComplex (ModuleCat.of k k) k
    (ModuleCat.of k k)).homologyπ 0 (X.constSingularCocycle k (𝟙 _))
  intCast_ofNat := fun n ↦ natCast_zsmul _ n
  intCast_negSucc_ofNat := fun n ↦ negSucc_zsmul _ n

end HodgeAtoms
