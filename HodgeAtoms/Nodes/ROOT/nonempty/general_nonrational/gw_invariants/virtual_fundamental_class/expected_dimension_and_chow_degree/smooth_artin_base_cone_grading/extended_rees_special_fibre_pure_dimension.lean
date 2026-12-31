module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_invert_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.localization_away_pure_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.polynomial_ring_pure_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.principal_hypersurface_pure_dimension

public section

namespace HodgeAtoms

open LaurentPolynomial TauCeti

/-- The special fibre of the extended Rees algebra has the pure dimension of the base. -/
@[blueprint "extended_rees_special_fibre_pure_dimension"]
theorem extendedReesAlgebra.specialFibre_isPureDimensional {k R : Type u}
    [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (J : Ideal R)
    (t : extendedReesAlgebra J) (ht : (t : LaurentPolynomial R) = T 1) {d : ℕ}
    (hR : IsPureDimensional d (PrimeSpectrum R)) :
    IsPureDimensional d (PrimeSpectrum (extendedReesAlgebra J ⧸ Ideal.span {t})) := by
  let A := extendedReesAlgebra J
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans ‹_›
    (extendedReesAlgebra.finiteType J (IsNoetherian.noetherian J))
  have : Algebra.FiniteType k (Polynomial R) :=
    Algebra.FiniteType.trans ‹Algebra.FiniteType k R› inferInstance
  have hlam : IsPureDimensional (d + 1) (PrimeSpectrum (LaurentPolynomial R)) :=
    (localizationAway_isPureDimensional_iff (k := k) (S := LaurentPolynomial R)
      (Polynomial.X : Polynomial R) Polynomial.X_mem_nonZeroDivisors (d + 1)).mpr
      (polynomial_isPureDimensional hR)
  let := (extendedReesAlgebra J).val.toRingHom.toAlgebra
  obtain ⟨hreg, hloc⟩ := extendedReesAlgebra.invert_parameter J t ht
  have hpure := (localizationAway_isPureDimensional_iff (k := k) t hreg (d + 1)).mp hlam
  let I : Ideal A := Ideal.span {t}
  apply (isPureDimensional_primeSpectrum_iff (R := A ⧸ I)).mpr
  intro q hq
  let p : Ideal A := q.comap (Ideal.Quotient.mk I)
  have hp : p ∈ I.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨q, hq, rfl⟩
  have hmap : p.map (Ideal.Quotient.mk I) = q :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  have e : ((A ⧸ I) ⧸ q) ≃+* (A ⧸ p) := by
    exact hmap ▸ DoubleQuot.quotQuotEquivQuotOfLE hp.le
  have hdim : ringKrullDim ((A ⧸ I) ⧸ q) = ringKrullDim (A ⧸ p) :=
    ringKrullDim_eq_of_ringEquiv e
  rw [hdim]
  refine principalHypersurface_pureDimension (k := k) t hreg d (fun r hr => ?_) p hp
  simpa using isPureDimensional_primeSpectrum_iff.mp hpure r hr

end HodgeAtoms
