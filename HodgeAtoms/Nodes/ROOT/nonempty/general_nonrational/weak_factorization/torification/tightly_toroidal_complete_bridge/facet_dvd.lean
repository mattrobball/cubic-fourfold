module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.flat_facets

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  {l : J → (Fin n → ℤ) →+ ℤ} {S : AddSubmonoid (Fin n → ℤ)}
  (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
  {sf xx : J → Fin n → ℤ}
  (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
  (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
  {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [Algebra (AddMonoidAlgebra K S) A]
  [Module.Flat (AddMonoidAlgebra K S) A]

/-- One chart: a monomial divides another in `A` exactly when their exponent
difference lies in `S`. -/
theorem algebraMap_single_dvd_single_iff {x x' : Fin n → ℤ}
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    (hx : x ∈ S) (hx' : x' ∈ S)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime) :
    algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)) ∣
      algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨x', hx'⟩ (1 : K)) ↔
    x' - x ∈ S := by
  classical
  constructor
  · intro hdvd
    refine (hS (x' - x)).mpr fun j => ?_
    by_contra hlt
    have hlt : l j (x' - x) < 0 := lt_of_not_ge hlt
    rw [map_sub] at hlt
    have hx0 : 0 ≤ l j x := (hS x).mp hx j
    have hx'0 : 0 ≤ l j x' := (hS x').mp hx' j
    have hπprime := facetPiAway_prime (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) h𝔭prime j
    obtain ⟨u, hu, hunit⟩ := facetPiAway_dvd (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j ⟨x, hx⟩
    obtain ⟨u', hu', hunit'⟩ := facetPiAway_dvd (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j ⟨x', hx'⟩
    obtain ⟨w, hw⟩ := hdvd
    have haway : algebraMap A (Localization.Away
          (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single ⟨sf j, hsfS j⟩ (1 : K))))
          (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K))) ∣
        algebraMap A (Localization.Away
          (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single ⟨sf j, hsfS j⟩ (1 : K))))
          (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single ⟨x', hx'⟩ (1 : K))) :=
      ⟨algebraMap A _ w, by rw [← map_mul, hw]⟩
    obtain ⟨w', hw'⟩ := haway
    rw [hu, hu'] at hw'
    dsimp only at hw'
    have hab : (l j x').toNat < (l j x).toNat := by omega
    obtain ⟨d, hd⟩ : ∃ d, (l j x).toNat = (l j x').toNat + d + 1 :=
      ⟨(l j x).toNat - (l j x').toNat - 1, by omega⟩
    rw [hd, pow_add, pow_add, pow_one] at hw'
    have harr : u' *
        (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ (l j x').toNat =
        ((facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ d *
          (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j) * u * w') *
          (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ (l j x').toNat := by
      linear_combination hw'
    have hcanc := mul_right_cancel₀
      (pow_ne_zero _ hπprime.ne_zero) harr
    have hdvdπ : facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j ∣ u' :=
      ⟨(facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ d * u * w', by
        rw [hcanc]; ring⟩
    exact hπprime.not_isUnit (isUnit_of_dvd_unit hdvdπ hunit')
  · intro hsub
    refine ⟨algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single ⟨x' - x, hsub⟩ (1 : K)), ?_⟩
    rw [← map_mul, AddMonoidAlgebra.single_mul_single]
    congr 2
    · exact Subtype.ext (by
        change x' = x + (x' - x)
        abel)
    · simp

/-- A monomial is a unit in `A` exactly when its exponent lies on every facet
hyperplane. -/
theorem isUnit_algebraMap_single_iff {x : Fin n → ℤ}
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    (hx : x ∈ S)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime) :
    IsUnit (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K))) ↔ ∀ j, l j x = 0 := by
  classical
  constructor
  · intro hu j
    have h0mem : (0 : Fin n → ℤ) ∈ S := zero_mem S
    have hdvd : algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)) ∣
        algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single ⟨0, h0mem⟩ (1 : K)) := by
      have h1 : algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single ⟨0, h0mem⟩ (1 : K)) = 1 := by
        have h00 : (⟨0, h0mem⟩ : S) = 0 := Subtype.ext rfl
        rw [h00, single_zero_one_eq_one, map_one]
      rw [h1]
      exact isUnit_iff_dvd_one.mp hu
    have hsub : 0 - x ∈ S :=
      (algebraMap_single_dvd_single_iff (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) hx h0mem h𝔭prime).mp hdvd
    have hle : l j x ≤ 0 := by
      have h2 := (hS (0 - x)).mp hsub j
      rw [map_sub, map_zero, zero_sub] at h2
      omega
    have hge : 0 ≤ l j x := (hS x).mp hx j
    omega
  · intro h0
    have hneg : -x ∈ S := (hS (-x)).mpr fun j => by
      rw [map_neg, h0 j]; simp
    refine ⟨Units.mkOfMulEqOne
      (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)))
      (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨-x, hneg⟩ (1 : K))) ?_, rfl⟩
    rw [← map_mul, AddMonoidAlgebra.single_mul_single]
    have h00 : (⟨x, hx⟩ : S) + ⟨-x, hneg⟩ = 0 := Subtype.ext (add_neg_cancel x)
    rw [h00, mul_one, single_zero_one_eq_one, map_one]

/-- Two monomials are associated in `A` exactly when their exponents have the
same value under every facet linear form. -/
theorem associated_algebraMap_single_iff {x x' : Fin n → ℤ}
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    (hx : x ∈ S) (hx' : x' ∈ S)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime) :
    Associated (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)))
      (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single ⟨x', hx'⟩ (1 : K))) ↔ ∀ j, l j x = l j x' := by
  classical
  constructor
  · intro hassoc j
    have h1 := hassoc.dvd
    have h2 := hassoc.symm.dvd
    have hsub1 : x' - x ∈ S :=
      (algebraMap_single_dvd_single_iff (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) hx hx' h𝔭prime).mp h1
    have hsub2 : x - x' ∈ S :=
      (algebraMap_single_dvd_single_iff (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) hx' hx h𝔭prime).mp h2
    have hle1 := (hS (x' - x)).mp hsub1 j
    have hle2 := (hS (x - x')).mp hsub2 j
    rw [map_sub] at hle1 hle2
    omega
  · intro heq
    exact associated_of_dvd_dvd
      ((algebraMap_single_dvd_single_iff (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) hx hx' h𝔭prime).mpr
        ((hS (x' - x)).mpr fun j => by rw [map_sub, heq j]; simp))
      ((algebraMap_single_dvd_single_iff (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) hx' hx h𝔭prime).mpr
        ((hS (x - x')).mpr fun j => by rw [map_sub, heq j]; simp))

end HodgeAtoms
