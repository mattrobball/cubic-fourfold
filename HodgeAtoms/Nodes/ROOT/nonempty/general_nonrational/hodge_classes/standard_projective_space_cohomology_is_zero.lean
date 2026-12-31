module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology

@[expose] public section

namespace HodgeAtoms

/-- For a commutative ring `k`, a projective coefficient module `R` and any `k`-module `M`,
singular cohomology of standard complex projective space vanishes in odd degrees and above twice
its complex dimension. -/
@[blueprint "standard_projective_space_cohomology_is_zero"]
theorem standardProjectiveSpaceCohomologyIsZero {k : Type} [CommRing k]
    (R M : ModuleCat.{0} k) [Module.Projective k R] (n m : ℕ)
    (hm : Odd m ∨ 2 * n < m) :
    CategoryTheory.Limits.IsZero ((TauCeti.singularCohomologyFunctor R k M m).obj
      (Opposite.op (TopCat.of (TauCeti.ComplexProjectiveSpace n)))) := by
  rcases hm with hOdd | hLarge
  · exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd R M hOdd
  · exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt R M hLarge

end HodgeAtoms
