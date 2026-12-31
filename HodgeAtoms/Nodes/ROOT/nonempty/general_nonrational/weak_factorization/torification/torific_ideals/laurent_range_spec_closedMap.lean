module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.laurent_range_isIntegral

public noncomputable section

namespace HodgeAtoms

/-- If the range of a `K`-algebra homomorphism to the Laurent polynomial ring is contained
in neither polynomial half, then the induced map on prime spectra is closed. -/
@[blueprint "laurent_range_spec_closedMap"]
theorem laurent_range_spec_closedMap {K : Type*} [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (f : A →ₐ[K] LaurentPolynomial K)
    (hneg : ¬ (f.range : Set (LaurentPolynomial K)) ⊆
      {g | ∀ n : ℤ, n < 0 → g.coeff n = 0})
    (hpos : ¬ (f.range : Set (LaurentPolynomial K)) ⊆
      {g | ∀ n : ℤ, 0 < n → g.coeff n = 0}) :
    IsClosedMap (PrimeSpectrum.comap f.toRingHom) :=
  PrimeSpectrum.isClosedMap_comap_of_isIntegral f.toRingHom
    (laurent_range_isIntegral f hneg hpos)

end HodgeAtoms
