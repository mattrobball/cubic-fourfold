module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import TauCeti.RingTheory.KrullDimension.Quotient
public import Mathlib.RingTheory.Polynomial.Quotient

public section

namespace HodgeAtoms

open Polynomial TauCeti

/-- A polynomial variable adds one to the dimension of every component of a pure-dimensional
Noetherian spectrum. -/
@[blueprint "polynomial_ring_pure_dimension"]
theorem polynomial_isPureDimensional {R : Type*} [CommRing R] [IsNoetherianRing R] {d : ℕ}
    (hR : IsPureDimensional d (PrimeSpectrum R)) :
    IsPureDimensional (d + 1) (PrimeSpectrum (Polynomial R)) := by
  rw [isPureDimensional_primeSpectrum_iff] at hR ⊢
  intro q hq
  have hprime : q.IsPrime := hq.isPrime
  have : (q.comap C).IsPrime := Ideal.comap_isPrime C q
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q.comap C) bot_le
  have : p.IsPrime := hp.isPrime
  have hpmap : (p.map C).IsPrime := inferInstance
  have hmap : p.map C ≤ q := Ideal.map_le_iff_le_comap.mpr hpq
  have heq : p.map C = q := hmap.antisymm (hq.2 ⟨hpmap, bot_le⟩ hmap)
  rw [← heq, ← ringKrullDim_eq_of_ringEquiv (Ideal.polynomialQuotientEquivQuotientPolynomial p),
    Polynomial.ringKrullDim_of_isNoetherianRing, hR p hp]
  simp

end HodgeAtoms
