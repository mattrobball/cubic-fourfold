module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot
public import HodgeAtoms.Nodes.Concepts.associated_graded_finite_type_of_fg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_special_fibre_pure_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.extended_rees_special_fibre_associated_graded
public import StacksFrontier.Algebra.Polynomial.Laurent

import TauCeti.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial

public section

open TauCeti

namespace HodgeAtoms
namespace doubleExtRees

universe v

private lemma pureDimensional_of_ringEquiv {R S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) {d : ℕ}
    (h : IsPureDimensional d (PrimeSpectrum R)) :
    IsPureDimensional d (PrimeSpectrum S) :=
  (Homeomorph.isPureDimensional_iff (PrimeSpectrum.homeomorphOfRingEquiv e)).mp h

private lemma associatedGraded_isPureDimensional
    {k A : Type v} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (J : Ideal A) {d : ℕ}
    (hA : IsPureDimensional d (PrimeSpectrum A)) :
    IsPureDimensional d (PrimeSpectrum J.AssociatedGraded) := by
  let t : HodgeAtoms.extendedReesAlgebra J :=
    ⟨LaurentPolynomial.T 1, fun m => by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · exact Ideal.zero_mem _⟩
  have hspec : IsPureDimensional d
      (PrimeSpectrum (HodgeAtoms.extendedReesAlgebra J ⧸ Ideal.span {t})) :=
    HodgeAtoms.extendedReesAlgebra.specialFibre_isPureDimensional
      (k := k) (R := A) J t rfl hA
  obtain ⟨e, _⟩ := HodgeAtoms.extendedReesAlgebra.specialFibre_associatedGraded J t rfl
  exact (Homeomorph.isPureDimensional_iff
    (PrimeSpectrum.homeomorphOfRingEquiv e.symm)).mp hspec

private lemma LaurentPolynomial_isPureDimensional
    {k A : Type v} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {d : ℕ}
    (hA : IsPureDimensional d (PrimeSpectrum A)) :
    IsPureDimensional (d + 1) (PrimeSpectrum (LaurentPolynomial A)) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType k (Polynomial A) :=
    Algebra.FiniteType.trans (S := A)
      (inferInstance : Algebra.FiniteType k A) inferInstance
  have hpoly := HodgeAtoms.polynomial_isPureDimensional (R := A) hA
  exact (HodgeAtoms.localizationAway_isPureDimensional_iff
    (k := k) (R := Polynomial A) (S := LaurentPolynomial A)
    (Polynomial.X) (Polynomial.X_mem_nonZeroDivisors) (d + 1)).mpr hpoly

private lemma associatedGraded_map_isPureDimensional
    {k A : Type v} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (K L : Ideal A) {d : ℕ}
    (hA : IsPureDimensional d (PrimeSpectrum A)) :
    let G := K.AssociatedGraded
    letI : CommRing G := inferInstanceAs (CommRing K.AssociatedGraded)
    letI : Algebra A G := inferInstanceAs (Algebra A K.AssociatedGraded)
    IsPureDimensional d
      (PrimeSpectrum (L.map (algebraMap A G)).AssociatedGraded) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let G := K.AssociatedGraded
  letI : CommRing G := inferInstanceAs (CommRing K.AssociatedGraded)
  letI : Algebra A G := inferInstanceAs (Algebra A K.AssociatedGraded)
  letI alg : Algebra k G := Algebra.compHom G (algebraMap k A)
  letI : SMul k G := alg.toSMul
  haveI : IsScalarTower k A G := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FiniteType k G :=
    Algebra.FiniteType.trans (S := A)
      (inferInstance : Algebra.FiniteType k A)
      (HodgeAtoms.associatedGradedFiniteTypeOfFG K (IsNoetherian.noetherian K))
  have hK : IsPureDimensional d (PrimeSpectrum G) :=
    associatedGraded_isPureDimensional (k := k) (A := A) K hA
  change IsPureDimensional d
    (PrimeSpectrum (L.map (algebraMap A G)).AssociatedGraded)
  exact associatedGraded_isPureDimensional (k := k) (A := G)
    (L.map (algebraMap A G)) hK

lemma exists_common_dim_and_bounds
    {k₀ : Type v} [Field k₀] {R : Type v} [CommRing R] [Nontrivial R]
    [Algebra k₀ R] [Algebra.FiniteType k₀ R]
    (hR : ∀ p q : Ideal R, p ∈ minimalPrimes R → q ∈ minimalPrimes R →
      ringKrullDim (R ⧸ p) = ringKrullDim (R ⧸ q)) (I J : Ideal R) :
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    ∃ n₀ : ℕ,
      (∀ Q ∈ minimalPrimes (doubleExtRees I J),
        ringKrullDim (doubleExtRees I J ⧸ Q) = ((n₀ + 2 : ℕ) : WithBot ℕ∞)) ∧
      IsPureDimensional n₀
        (PrimeSpectrum (I.map (algebraMap R J.AssociatedGraded)).AssociatedGraded) ∧
      IsPureDimensional n₀
        (PrimeSpectrum (J.map (algebraMap R I.AssociatedGraded)).AssociatedGraded) := by
  classical
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k₀ R
  let GJ := J.AssociatedGraded
  letI : CommRing GJ := inferInstanceAs (CommRing J.AssociatedGraded)
  letI : Algebra R GJ := inferInstanceAs (Algebra R J.AssociatedGraded)
  let GI := I.AssociatedGraded
  letI : CommRing GI := inferInstanceAs (CommRing I.AssociatedGraded)
  letI : Algebra R GI := inferInstanceAs (Algebra R I.AssociatedGraded)
  change ∃ n₀ : ℕ,
      (∀ Q ∈ minimalPrimes (doubleExtRees I J),
        ringKrullDim (doubleExtRees I J ⧸ Q) = ((n₀ + 2 : ℕ) : WithBot ℕ∞)) ∧
      IsPureDimensional n₀
        (PrimeSpectrum (I.map (algebraMap R GJ)).AssociatedGraded) ∧
      IsPureDimensional n₀
        (PrimeSpectrum (J.map (algebraMap R GI)).AssociatedGraded)
  obtain ⟨p0, hp0⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal R)) (by
    simpa using (bot_ne_top : (⊥ : Ideal R) ≠ ⊤))
  haveI : p0.IsPrime := Ideal.IsMinimalPrime.isPrime hp0
  haveI : Algebra.FiniteType k₀ (R ⧸ p0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k₀ p0)
      (Ideal.Quotient.mkₐ_surjective k₀ p0)
  let n₀ : ℕ := (Algebra.trdeg k₀ (R ⧸ p0)).toNat
  have hdim0 : ringKrullDim (R ⧸ p0) = (n₀ : WithBot ℕ∞) := by
    simpa [n₀] using TauCeti.ringKrullDim_eq_toNat_trdeg k₀ (R ⧸ p0)
  have hRpure : IsPureDimensional n₀ (PrimeSpectrum R) :=
    (TauCeti.isPureDimensional_primeSpectrum_iff (R := R) (d := n₀)).mpr fun p hp =>
      (hR p p0 hp hp0).trans hdim0
  -- Laurent polynomial rings add one to the pure dimension twice.
  have hL1 := LaurentPolynomial_isPureDimensional (k := k₀) (A := R) hRpure
  haveI : Algebra.FiniteType k₀ (LaurentPolynomial R) :=
    Algebra.FiniteType.trans (S := R)
      (inferInstance : Algebra.FiniteType k₀ R)
      (Stacks.LaurentPolynomial.finiteType R)
  have hL2 := LaurentPolynomial_isPureDimensional (k := k₀)
    (A := LaurentPolynomial R) hL1
  -- Transfer from the iterated Laurent ring to `AddMonoidAlgebra R (ℤ × ℤ)`.
  have hAdd : IsPureDimensional (n₀ + 2)
      (PrimeSpectrum (AddMonoidAlgebra R (ℤ × ℤ))) := by
    refine pureDimensional_of_ringEquiv
      (AddMonoidAlgebra.curryRingEquiv (R := R) (M := ℤ) (N := ℤ)).symm ?_
    simpa using hL2
  -- `B(I, J)` is a localization of `AddMonoidAlgebra R (ℤ × ℤ)` at `u * v`.
  let B := doubleExtRees I J
  letI : Algebra k₀ B :=
    ((algebraMap R B).comp (algebraMap k₀ R)).toAlgebra
  haveI : IsScalarTower k₀ R B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FiniteType k₀ B :=
    Algebra.FiniteType.trans (S := R)
      (inferInstance : Algebra.FiniteType k₀ R)
      (doubleExtRees.finiteType I J)
  have hBpure : IsPureDimensional (n₀ + 2) (PrimeSpectrum B) := by
    haveI : IsLocalization.Away (u I J * v I J) (AddMonoidAlgebra R (ℤ × ℤ)) :=
      isLocalization_uv I J
    exact (HodgeAtoms.localizationAway_isPureDimensional_iff
      (k := k₀) (R := B) (S := AddMonoidAlgebra R (ℤ × ℤ))
      (u I J * v I J) (isRegular_uv I J).mem_nonZeroDivisors
      (n₀ + 2)).mp hAdd
  have hBmin : ∀ Q ∈ minimalPrimes (doubleExtRees I J),
      ringKrullDim (doubleExtRees I J ⧸ Q) = ((n₀ + 2 : ℕ) : WithBot ℕ∞) :=
    (TauCeti.isPureDimensional_primeSpectrum_iff
      (R := doubleExtRees I J) (d := n₀ + 2)).mp hBpure
  -- Pure dimensions of the two iterated cones, applying the second-stage
  -- generic lemma at each first graded ring.
  have hGIJraw := associatedGraded_map_isPureDimensional (k := k₀) (A := R)
    (K := J) (L := I) hRpure
  have hGJIraw := associatedGraded_map_isPureDimensional (k := k₀) (A := R)
    (K := I) (L := J) hRpure
  have hGIJpure : IsPureDimensional n₀
      (PrimeSpectrum (I.map (algebraMap R GJ)).AssociatedGraded) := hGIJraw
  have hGJIpure : IsPureDimensional n₀
      (PrimeSpectrum (J.map (algebraMap R GI)).AssociatedGraded) := hGJIraw
  exact ⟨n₀, hBmin, hGIJpure, hGJIpure⟩

end doubleExtRees

namespace Stack

universe u

/-- For a prime centre of pure codimension equal to the number of generators,
the initial forms of the generators are algebraically independent over the centre. -/
theorem regularSpecialization_symbolInjective
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (I : Ideal R) [I.IsPrime] {n c : ℕ} (v : Fin c → R) (hv : ∀ i, v i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range v))
    (hR : IsPureDimensional (n + c) (PrimeSpectrum R))
    (hI : IsPureDimensional n (PrimeSpectrum (R ⧸ I))) :
    Function.Injective (Ideal.AssociatedGraded.mvPolynomialHom I hv) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have hbase : ringKrullDim (R ⧸ I) = n := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact isPureDimensional_iff_topologicalKrullDim_eq.mp hI
  have hpoly : ringKrullDim (MvPolynomial (Fin c) (R ⧸ I)) = ↑(n + c) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, hbase, Nat.card_fin,
      Nat.cast_add]
  have hfin := FiniteRingKrullDim.of_ringKrullDim_eq_natCast hpoly
  let φ : MvPolynomial (Fin c) (R ⧸ I) →+* I.AssociatedGraded :=
    (Ideal.AssociatedGraded.mvPolynomialHom I hv).toRingHom
  have hsurj : Function.Surjective φ :=
    Ideal.AssociatedGraded.mvPolynomialHom_surjective hv hgen
  have hcrit := @RingHom.injective_iff_ringKrullDim_le_of_surjective
    (MvPolynomial (Fin c) (R ⧸ I)) I.AssociatedGraded _ _ hfin _ φ hsurj
  change Function.Injective φ
  rw [hcrit]
  have : Nontrivial I.AssociatedGraded :=
    (Ideal.AssociatedGraded.algebraMap_quotient_injective (I := I)).nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum I.AssociatedGraded))
  have hgr := doubleExtRees.associatedGraded_isPureDimensional (k := K) I hR
  rw [hpoly, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← isPureDimensional_iff.mp hgr _ (irreducibleComponent_mem_irreducibleComponents x)]
  exact topologicalKrullDim_subspace_le _ _

end Stack
end HodgeAtoms
