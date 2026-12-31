module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

public section

namespace HodgeAtoms

open AlgebraicGeometry TauCeti Topology

/-- In a finite-type algebra over a field, localizing at a nonzerodivisor
preserves and reflects pure dimension. -/
@[blueprint "localization_away_pure_dimension"]
theorem localizationAway_isPureDimensional_iff {k R : Type u} {S : Type v}
    [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra R S] (t : R) [IsLocalization.Away t S] (ht : t ∈ nonZeroDivisors R)
    (d : ℕ) : IsPureDimensional d (PrimeSpectrum S) ↔ IsPureDimensional d (PrimeSpectrum R) := by
  let e := PrimeSpectrum.comap (algebraMap R S)
  have he : IsOpenEmbedding e := PrimeSpectrum.localization_away_isOpenEmbedding S t
  let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hf : LocallyOfFiniteType f := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change (algebraMap k R).FiniteType
    exact RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType k R›
  have hdim (Z : Set (PrimeSpectrum R)) (hZ : Z ∈ irreducibleComponents (PrimeSpectrum R))
      (U : Set (PrimeSpectrum R)) (hU : IsOpen U) (hZU : (Z ∩ U).Nonempty) :
      topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim Z :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType f hZ.1
      (isClosed_of_mem_irreducibleComponents Z hZ) hU hZU
  refine ⟨fun hS => isPureDimensional_iff.mpr (fun Z hZ => ?_),
    fun hR => hR.of_isOpenEmbedding hdim he⟩
  have hmeet : (Z ∩ Set.range e).Nonempty := by
    rw [PrimeSpectrum.localization_away_comap_range S t]
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hZ
    obtain ⟨q, hq, rfl⟩ := hZ
    refine ⟨⟨q, hq.isPrime⟩, ?_, ?_⟩
    · change (q : Set R) ⊆ q
      exact Set.Subset.rfl
    · exact (PrimeSpectrum.mem_basicOpen _ _).mpr fun h =>
        notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hq ht
  have hpre := preimage_mem_irreducibleComponents hZ he hmeet
  rw [← hdim Z hZ _ he.isOpen_range hmeet, ← he.isEmbedding.topologicalKrullDim_preimage]
  exact isPureDimensional_iff.mp hS _ hpre

end HodgeAtoms
