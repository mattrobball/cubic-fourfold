module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_ideal_inter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.monomial_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.MonoidAlgebra.Support
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Ideal.Height
import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.Algebra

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

section FacetFlat

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The facet prime ideal of `A`: the extension of the monomial ideal defined by
`1 ≤ l j x`. -/
noncomputable def facetPrimeIdeal (j : J) : Ideal A :=
  Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
    (monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1))

/-- The map from a facet monoid algebra to the localization of `A` away from the
facet monomial, induced by the flat map `K[S] → A`. -/
noncomputable def facetAwayMap (j : J) :
    AddMonoidAlgebra K (facetSubmonoid (l := l) j) →+*
      Localization.Away (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))) := by
  letI : Algebra (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) :=
    (AddMonoidAlgebra.mapDomainRingHom K
      (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))).toAlgebra
  have hincl : ∀ y : S, AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j) y =
      ⟨y.1, (mem_facetSubmonoid (l := l)).mpr ((hS y.1).mp y.2 j)⟩ :=
    fun y => Subtype.ext rfl
  have hmapj : ∀ (x : S) (c : K),
      algebraMap (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          (AddMonoidAlgebra.single x c) =
        AddMonoidAlgebra.single
          ⟨x.1, (mem_facetSubmonoid (l := l)).mpr ((hS x.1).mp x.2 j)⟩ c := by
    intro x c
    show AddMonoidAlgebra.mapDomainRingHom K
        (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))
        (AddMonoidAlgebra.single x c) = _
    simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, hincl]
  haveI : IsLocalization (Submonoid.powers (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))
      (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) :=
    facet_isLocalization (l := l) hS (hsfS j) (hsf0 j) (hsfpos j) hmapj
  exact IsLocalization.map
    (M := Submonoid.powers (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))
    (T := Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
    (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
    (algebraMap (AddMonoidAlgebra K S) A) (by
      intro y hy
      rw [Submonoid.mem_comap]
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y _).mp hy
      rw [map_pow]
      exact (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩)

/-- The image of the facet prime monomial in the localization of `A` away from the
facet monomial. -/
noncomputable def facetPiAway (j : J) :
    Localization.Away (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))) :=
  facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (A := A) j
    (facetPi (K := K) (l := l) j (hxx j))

omit [DecidableEq J] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat (AddMonoidAlgebra K S) A] in
/-- The facet prime monomial in the localization is the image of the facet prime
monomial. -/
theorem facetPiAway_eq_single (j : J) :
    facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) j =
      facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
        (A := A) j
        (AddMonoidAlgebra.single
          ⟨xx j, (mem_facetSubmonoid (l := l)).mpr (by have h1 := hxx j; omega)⟩
          (1 : K)) := by
  rw [facetPiAway, facetPi_eq_single]

omit [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] in
/-- Monomials of `K[S]` map to nonzero elements of a flat domain algebra: a monomial
is a regular element of `K[S]`, and flat algebras over a domain are torsion-free. -/
theorem algebraMap_single_ne_zero (x : S) :
    algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single x (1 : K)) ≠ 0 := by
  classical
  haveI : IsDomain (AddMonoidAlgebra K S) := torsionFreeAddMonoidAlgebraIsDomain S K
  have hinj : Function.Injective
      (fun y : AddMonoidAlgebra K S => AddMonoidAlgebra.single x (1 : K) * y) := by
    intro a b hab
    ext m
    have h2 := congrArg (fun z : AddMonoidAlgebra K S => z.coeff (x + m)) hab
    simpa [AddMonoidAlgebra.coeff_single_mul_add] using h2
  have hreg : IsRegular (AddMonoidAlgebra.single x (1 : K)) :=
    ⟨hinj, fun a b hab => hinj (by
      show AddMonoidAlgebra.single x (1 : K) * a = AddMonoidAlgebra.single x (1 : K) * b
      rw [mul_comm (AddMonoidAlgebra.single x (1 : K)) a,
        mul_comm (AddMonoidAlgebra.single x (1 : K)) b]
      exact hab)⟩
  intro h0
  have hsmul : (AddMonoidAlgebra.single x (1 : K)) • (1 : A) = 0 := by
    rw [Algebra.smul_def, h0, zero_mul]
  have hinj2 := Module.IsTorsionFree.isSMulRegular (R := AddMonoidAlgebra K S) (M := A) hreg
  have h10 : (1 : A) = 0 := hinj2 (by simp [hsmul])
  exact one_ne_zero h10

omit [DecidableEq J] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat (AddMonoidAlgebra K S) A] in
/-- The facet map agrees with the flat map on elements coming from `K[S]`. -/
theorem facetAwayMap_mapDomainRingHom (j : J) (r : AddMonoidAlgebra K S) :
    facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (A := A) j
        (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)) r) =
      algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A r) := by
  letI : Algebra (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) :=
    (AddMonoidAlgebra.mapDomainRingHom K
      (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))).toAlgebra
  show facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (A := A) j
        (algebraMap (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) r) =
      algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A r)
  simp [facetAwayMap]

/-- The facet map sends the facet monomial of an exponent of `S` to the image of the
corresponding monomial of `A`. -/
theorem facetAwayMap_single (j : J) (x : S) :
    facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (A := A) j
        (AddMonoidAlgebra.single
          ⟨x.1, (mem_facetSubmonoid (l := l)).mpr ((hS x.1).mp x.2 j)⟩ (1 : K)) =
      algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single x (1 : K))) := by
  classical
  have hincl : ∀ y : S, AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j) y =
      ⟨y.1, (mem_facetSubmonoid (l := l)).mpr ((hS y.1).mp y.2 j)⟩ :=
    fun y => Subtype.ext rfl
  have h1 : (AddMonoidAlgebra.single
        ⟨x.1, (mem_facetSubmonoid (l := l)).mpr ((hS x.1).mp x.2 j)⟩ (1 : K) :
        AddMonoidAlgebra K (facetSubmonoid (l := l) j)) =
      AddMonoidAlgebra.mapDomainRingHom K
        (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))
        (AddMonoidAlgebra.single x (1 : K)) := by
    simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, hincl]
  rw [h1]
  exact facetAwayMap_mapDomainRingHom (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
    (hsfpos := hsfpos) (A := A) j _

/-- In the facet localization, a monomial factors as the facet prime power times a
unit. -/
theorem facetPiAway_dvd (j : J) (x : S) :
    ∃ u : Localization.Away (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))),
      algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single x (1 : K))) =
        (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
          (hxx := hxx) (A := A) j) ^ (l j x.1).toNat * u ∧ IsUnit u := by
  classical
  have hx0 : 0 ≤ l j x.1 := (hS x.1).mp x.2 j
  have hmem1 : x.1 - (l j x.1).toNat • xx j ∈ facetSubmonoid (l := l) j :=
    (mem_facetSubmonoid (l := l)).mpr (by
      rw [map_sub, map_nsmul, hxx j, nsmul_eq_mul, mul_one]; omega)
  have hmem2 : (l j x.1).toNat • xx j - x.1 ∈ facetSubmonoid (l := l) j :=
    (mem_facetSubmonoid (l := l)).mpr (by
      rw [map_sub, map_nsmul, hxx j, nsmul_eq_mul, mul_one]; omega)
  have hunit_facet : IsUnit (AddMonoidAlgebra.single
      (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ : facetSubmonoid (l := l) j) (1 : K)) := by
    refine ⟨Units.mkOfMulEqOne
      (AddMonoidAlgebra.single
        (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ : facetSubmonoid (l := l) j) (1 : K))
      (AddMonoidAlgebra.single
        (⟨(l j x.1).toNat • xx j - x.1, hmem2⟩ : facetSubmonoid (l := l) j) (1 : K)) ?_, rfl⟩
    rw [AddMonoidAlgebra.single_mul_single]
    have hsub : (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ : facetSubmonoid (l := l) j) +
        ⟨(l j x.1).toNat • xx j - x.1, hmem2⟩ = 0 :=
      Subtype.ext (by
        change (x.1 - (l j x.1).toNat • xx j) + ((l j x.1).toNat • xx j - x.1) = 0
        abel)
    rw [hsub, mul_one]
    exact single_zero_one_eq_one
  obtain ⟨U, hU⟩ := hunit_facet
  refine ⟨facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
      (A := A) j
      (AddMonoidAlgebra.single
        (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ : facetSubmonoid (l := l) j) (1 : K)), ?_, ?_⟩
  · have hfact : (AddMonoidAlgebra.single
        ⟨x.1, (mem_facetSubmonoid (l := l)).mpr hx0⟩ (1 : K) :
        AddMonoidAlgebra K (facetSubmonoid (l := l) j)) =
      (facetPi (K := K) (l := l) j (hxx j)) ^ (l j x.1).toNat *
        AddMonoidAlgebra.single
          (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ : facetSubmonoid (l := l) j) (1 : K) := by
      rw [facetPi_pow_eq_single (l := l) (hxx j), AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      exact Subtype.ext (by
        change x.1 = (l j x.1).toNat • xx j + (x.1 - (l j x.1).toNat • xx j)
        rw [add_comm, sub_add_cancel])
    calc algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single x (1 : K)))
        = facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
            (A := A) j
            (AddMonoidAlgebra.single
              ⟨x.1, (mem_facetSubmonoid (l := l)).mpr hx0⟩ (1 : K)) :=
          (facetAwayMap_single (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (A := A) j x).symm
      _ = facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
            (A := A) j
            ((facetPi (K := K) (l := l) j (hxx j)) ^ (l j x.1).toNat *
              AddMonoidAlgebra.single
                (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ :
                  facetSubmonoid (l := l) j) (1 : K)) := by rw [hfact]
      _ = (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
              (hxx := hxx) (A := A) j) ^ (l j x.1).toNat *
            facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
              (A := A) j
              (AddMonoidAlgebra.single
                (⟨x.1 - (l j x.1).toNat • xx j, hmem1⟩ :
                  facetSubmonoid (l := l) j) (1 : K)) := by
          rw [map_mul, map_pow]
          rfl
  · exact ⟨Units.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (A := A) j).toMonoidHom U, by simp [hU]⟩

/-- Flatness commutes extension of an ideal of a facet monoid algebra with
contraction along the localization: extending the contraction of an ideal of the
facet algebra to `A` is contracting its extension along the facet map. -/
theorem facetPrimeIdeal_eq_comap_map (j : J)
    (I : Ideal (AddMonoidAlgebra K (facetSubmonoid (l := l) j))) :
    Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
        (Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))) I) =
      Ideal.comap (algebraMap A _)
        (Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (A := A) j) I) := by
  classical
  letI : Algebra (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) :=
    (AddMonoidAlgebra.mapDomainRingHom K
      (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))).toAlgebra
  have hincl : ∀ y : S, AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j) y =
      ⟨y.1, (mem_facetSubmonoid (l := l)).mpr ((hS y.1).mp y.2 j)⟩ :=
    fun y => Subtype.ext rfl
  have hmapj : ∀ (x : S) (c : K),
      algebraMap (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          (AddMonoidAlgebra.single x c) =
        AddMonoidAlgebra.single
          ⟨x.1, (mem_facetSubmonoid (l := l)).mpr ((hS x.1).mp x.2 j)⟩ c := by
    intro x c
    show AddMonoidAlgebra.mapDomainRingHom K
        (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))
        (AddMonoidAlgebra.single x c) = _
    simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, hincl]
  haveI : IsLocalization (Submonoid.powers (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))
      (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) :=
    facet_isLocalization (l := l) hS (hsfS j) (hsf0 j) (hsfpos j) hmapj
  have hloc : IsLocalization (Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
      (TensorProduct (AddMonoidAlgebra K S)
        (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A) := by
    have h := (isLocalizedModule_iff_isLocalization).mp
      (inferInstance : IsLocalizedModule
        (Submonoid.powers (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))
        (IsScalarTower.toAlgHom (AddMonoidAlgebra K S) A
          (TensorProduct (AddMonoidAlgebra K S)
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A)).toLinearMap)
    rwa [Algebra.algebraMapSubmonoid_powers] at h
  haveI := hloc
  set ζ := IsLocalization.algEquiv
    (Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
    (TensorProduct (AddMonoidAlgebra K S)
      (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A)
    (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) with hζdef
  have hAlg : algebraMap (AddMonoidAlgebra K S)
        (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) =
      AddMonoidAlgebra.mapDomainRingHom K
        (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)) := rfl
  have hTau := Ideal.map_comap_algebraMap_eq_of_flat (R := AddMonoidAlgebra K S) (S := A)
    (T := AddMonoidAlgebra K (facetSubmonoid (l := l) j)) I
  rw [hAlg] at hTau
  have hfacetAwayMap_eq : facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (A := A) j =
      ζ.toRingHom.comp ((Algebra.TensorProduct.includeLeft
        (R := AddMonoidAlgebra K S)
        (A := AddMonoidAlgebra K (facetSubmonoid (l := l) j)) (B := A) :
        AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
          TensorProduct (AddMonoidAlgebra K S)
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom) := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply]
    have h1 : ζ (Algebra.TensorProduct.includeLeft (S := AddMonoidAlgebra K S)
          (algebraMap (AddMonoidAlgebra K S)
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) r)) =
        algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A r) := by
      rw [Algebra.TensorProduct.includeLeft_apply,
        Algebra.algebraMap_eq_smul_one (R := AddMonoidAlgebra K S)
          (A := AddMonoidAlgebra K (facetSubmonoid (l := l) j)) r,
        TensorProduct.smul_tmul]
      have h2 : (r • (1 : A)) = algebraMap (AddMonoidAlgebra K S) A r :=
        (Algebra.algebraMap_eq_smul_one r).symm
      rw [h2]
      exact ζ.commutes _
    exact (facetAwayMap_mapDomainRingHom (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (A := A) j r).trans h1.symm
  have htrans : (Ideal.map (Algebra.TensorProduct.includeRight :
        AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
          TensorProduct (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))) I).comap
        (Algebra.TensorProduct.includeLeft :
          A →ₐ[AddMonoidAlgebra K S] TensorProduct (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))) =
      Ideal.comap (algebraMap A _)
        (Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (A := A) j) I) := by
    ext a
    simp only [Ideal.mem_comap]
    have h1 : ∀ z : TensorProduct (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j)),
        Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) z ∈
          Ideal.map (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S)
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom I ↔
        z ∈ Ideal.map (Algebra.TensorProduct.includeRight :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S) A
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom I := by
      intro z
      have hhom : (Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom.comp
            (Algebra.TensorProduct.includeRight :
              AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
                TensorProduct (AddMonoidAlgebra K S) A
                  (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom =
          (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S)
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom := by
        apply RingHom.ext
        intro x
        simp only [RingHom.comp_apply]
        simp [Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.comm_tmul]
      have hmapeq : Ideal.map (Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom
          (Ideal.map (Algebra.TensorProduct.includeRight :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S) A
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom I) =
        Ideal.map (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S)
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom I := by
        rw [Ideal.map_map, hhom]
      constructor
      · intro hz
        rw [← hmapeq] at hz
        have hz2 : z ∈ Ideal.comap (Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
              (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom
            (Ideal.map (Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
              (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom
              (Ideal.map (Algebra.TensorProduct.includeRight :
                AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
                  TensorProduct (AddMonoidAlgebra K S) A
                    (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom I)) := hz
        have hfcomm : Function.Bijective (Algebra.TensorProduct.comm
            (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).toRingHom :=
          (Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))).bijective
        rwa [Ideal.comap_map_of_bijective _ hfcomm] at hz2
      · intro hz
        rw [← hmapeq]
        exact Ideal.mem_map_of_mem _ hz
    have h2 : ∀ z : TensorProduct (AddMonoidAlgebra K S)
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A,
        ζ z ∈ Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (A := A) j) I ↔
        z ∈ Ideal.map (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S)
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom I := by
      intro z
      have hmapeq2 : Ideal.map ζ.toRingHom
          (Ideal.map (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S)
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom I) =
        Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (A := A) j) I := by
        rw [Ideal.map_map, hfacetAwayMap_eq]
      constructor
      · intro hz
        rw [← hmapeq2] at hz
        have hz2 : z ∈ Ideal.comap ζ.toRingHom
            (Ideal.map ζ.toRingHom
              (Ideal.map (Algebra.TensorProduct.includeLeft :
                AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
                  TensorProduct (AddMonoidAlgebra K S)
                    (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A).toRingHom I)) := hz
        have hfζ : Function.Bijective ζ.toRingHom := ζ.bijective
        rwa [Ideal.comap_map_of_bijective _ hfζ] at hz2
      · intro hz
        rw [← hmapeq2]
        exact Ideal.mem_map_of_mem _ hz
    have hζa : ζ (Algebra.TensorProduct.includeRight
          (R := AddMonoidAlgebra K S)
          (A := AddMonoidAlgebra K (facetSubmonoid (l := l) j)) (B := A) a) =
        algebraMap A _ a := ζ.commutes a
    have hcommA : Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          (Algebra.TensorProduct.includeLeft (S := AddMonoidAlgebra K S) a) =
        Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra K S)
          (A := AddMonoidAlgebra K (facetSubmonoid (l := l) j)) (B := A) a := by
      simp [Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.comm_tmul]
    calc (Algebra.TensorProduct.includeLeft a ∈
          Ideal.map (Algebra.TensorProduct.includeRight :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S) A
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j))) I)
        ↔ Algebra.TensorProduct.comm (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
            (Algebra.TensorProduct.includeLeft (S := AddMonoidAlgebra K S) a) ∈
          Ideal.map (Algebra.TensorProduct.includeLeft :
            AddMonoidAlgebra K (facetSubmonoid (l := l) j) →ₐ[AddMonoidAlgebra K S]
              TensorProduct (AddMonoidAlgebra K S)
                (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) A) I :=
          (h1 _).symm
      _ ↔ ζ (Algebra.TensorProduct.includeRight (R := AddMonoidAlgebra K S)
            (A := AddMonoidAlgebra K (facetSubmonoid (l := l) j)) (B := A) a) ∈
          Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (A := A) j) I := by
          rw [hcommA]
          exact (h2 _).symm
      _ ↔ algebraMap A _ a ∈ Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS)
            (hsf0 := hsf0) (hsfpos := hsfpos) (A := A) j) I := by rw [hζa]
  rw [hTau, htrans]

/-- A facet prime ideal is the contraction of the span of the facet prime monomial
in the facet localization. -/
theorem facetPrimeIdeal_eq_comap (j : J) :
    facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j =
      Ideal.comap (algebraMap A _)
        (Ideal.span
          {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j}) := by
  classical
  have hcomap_eq : monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) =
      Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
        (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ 1}) := by
    ext r
    rw [mem_monomialIdeal_iff (l := l) hS,
      mem_comap_mapDomainRingHom_span_facetPi_pow_iff (l := l) hS (hxx j)]
    simp only [pow_one, Nat.cast_one]
    constructor
    · intro hr x hx
      have h1 := hr x hx j
      simpa using h1
    · intro hr x hx k
      by_cases hkj : k = j
      · subst hkj
        simpa using hr x hx
      · have h0 : (0 : ℤ) ≤ l k x.1 := (hS x.1).mp x.2 k
        simp only [Pi.single_apply, ite_eq_right hkj, Nat.cast_zero]
        exact h0
  calc facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j =
        Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
          (Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
              (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
            (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ 1})) := by
        rw [facetPrimeIdeal, hcomap_eq]
    _ = Ideal.comap (algebraMap A _)
          (Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (A := A) j)
            (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ 1})) :=
        facetPrimeIdeal_eq_comap_map (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (A := A) j _
    _ = Ideal.comap (algebraMap A _)
          (Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j}) := by
        congr 1
        simp [Ideal.map_span, facetPiAway]

/-- Membership in a facet prime ideal is detected in the facet localization. -/
theorem mem_facetPrimeIdeal_iff (j : J) (a : A) :
    algebraMap A _ a ∈
        Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j} ↔
      a ∈ facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j := by
  rw [facetPrimeIdeal_eq_comap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
    (hsfpos := hsfpos) (hxx := hxx) (A := A) j]
  exact (Ideal.mem_comap).symm

omit [Fintype J] in
/-- The facet monomial itself does not lie in its facet prime ideal: otherwise it
would lie in the extension of the intersection with its own span, forcing `1` into
the prime ideal. -/
theorem algebraMap_single_sf_notMem_facetPrimeIdeal
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) (hsf0 : ∀ j, l j (sf j) = 0)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime) (j : J) :
    algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) ∉
      facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j := by
  classical
  intro hj
  have hmem : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) ∈
      Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
        (monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) ⊓
          Ideal.span {AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)}) := by
    rw [Stacks.Ideal.map_inf_of_flat]
    exact ⟨hj, Ideal.mem_map_of_mem _
      (Ideal.mem_span_singleton_self _)⟩
  have hmem2 : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) ∈
      Submodule.span A ((algebraMap (AddMonoidAlgebra K S) A) ''
        ↑(monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) ⊓
          Ideal.span {AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)})) := by
    exact hmem
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hmem2
  have hgI : ∀ i, ∃ t ∈ (monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) ⊓
        Ideal.span {AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)}),
      algebraMap (AddMonoidAlgebra K S) A t = (g i : A) := fun i => (g i).2
  choose t ht ht_eq using hgI
  have ht_decomp : ∀ i, ∃ s ∈ monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1),
      t i = AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K) * s := by
    intro i
    have htI : t i ∈ monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) :=
      (Submodule.mem_inf.mp (ht i)).1
    have htS : t i ∈ Ideal.span
        {AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)} :=
      (Submodule.mem_inf.mp (ht i)).2
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp htS
    refine ⟨s, ?_, hs⟩
    rw [mem_monomialIdeal_iff (l := l) hS] at htI ⊢
    intro x hx k
    have hx0 : 0 ≤ l k x.1 := (hS x.1).mp x.2 k
    by_cases hkj : k = j
    · have hz : (⟨sf j, hsfS j⟩ : S) + x ∈ (t i).coeff.support := by
        rw [hs, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
        exact Finsupp.mem_support_iff.mp hx
      have h1 := htI _ hz j
      simp only [Pi.single_eq_same, Nat.cast_one] at h1
      rw [hkj]
      simp only [Pi.single_eq_same, Nat.cast_one]
      have hval : l j ((⟨sf j, hsfS j⟩ : S) + x).1 = l j x.1 := by
        simp [AddSubmonoid.coe_add, map_add, hsf0 j]
      omega
    · simp only [Pi.single_apply, ite_eq_right hkj, Nat.cast_zero]
      exact hx0
  choose s hsI hs_eq using ht_decomp
  have hχ : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) =
      algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) *
        (∑ i, c i * algebraMap (AddMonoidAlgebra K S) A (s i)) := by
    calc algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))
        = ∑ i, c i • (g i : A) := hg.symm
      _ = ∑ i, c i * (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) *
            algebraMap (AddMonoidAlgebra K S) A (s i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_eq_mul, ← ht_eq i, hs_eq i, map_mul]
      _ = algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)) *
          (∑ i, c i * algebraMap (AddMonoidAlgebra K S) A (s i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hsum1 : (∑ i, c i * algebraMap (AddMonoidAlgebra K S) A (s i)) = 1 :=
    mul_left_cancel₀ (algebraMap_single_ne_zero (K := K) (A := A) (⟨sf j, hsfS j⟩ : S))
      (by rw [mul_one]; exact hχ.symm)
  have h1mem : (1 : A) ∈ facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j := by
    rw [← hsum1]
    apply sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (hsI i))
  exact (h𝔭prime j).ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)

/-- Some translate of the facet prime exponent by the facet-interior exponent lies
in `S`, and the corresponding monomial identity holds in the localization. -/
theorem facetPiAway_exists_mul_eq (j : J) :
    ∃ N0 : ℕ, ∃ hy0 : xx j + N0 • sf j ∈ S,
      facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j *
        (algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) ^ N0 =
      algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨xx j + N0 • sf j, hy0⟩ : S) (1 : K))) := by
  classical
  obtain ⟨N0, hN0⟩ := facet_common_uniform (l := l) hS (hsf0 j) (hsfpos j) {xx j}
  have hy0 : xx j + N0 • sf j ∈ S :=
    hN0 _ (Finset.mem_singleton_self _) (by have h1 := hxx j; omega)
  refine ⟨N0, hy0, ?_⟩
  calc facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j *
        (algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) ^ N0
      = facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
            (A := A) j
            (AddMonoidAlgebra.single
              ⟨xx j, (mem_facetSubmonoid (l := l)).mpr (by have h1 := hxx j; omega)⟩
              (1 : K)) *
          (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
            (A := A) j
            (AddMonoidAlgebra.single
              ⟨sf j, (mem_facetSubmonoid (l := l)).mpr ((hS (sf j)).mp (hsfS j) j)⟩
              (1 : K))) ^ N0 := by
        rw [facetPiAway_eq_single (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j,
          ← facetAwayMap_single (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (A := A) j (⟨sf j, hsfS j⟩ : S)]
    _ = facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
          (A := A) j
          (AddMonoidAlgebra.single
              ⟨xx j, (mem_facetSubmonoid (l := l)).mpr (by have h1 := hxx j; omega)⟩
              (1 : K) *
            (AddMonoidAlgebra.single
              ⟨sf j, (mem_facetSubmonoid (l := l)).mpr ((hS (sf j)).mp (hsfS j) j)⟩
              (1 : K)) ^ N0) := by
        rw [map_mul, map_pow]
    _ = facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos)
          (A := A) j
          (AddMonoidAlgebra.single
            ⟨xx j + N0 • sf j, (mem_facetSubmonoid (l := l)).mpr ((hS _).mp hy0 j)⟩
            (1 : K)) := by
        congr 1
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow,
          mul_one]
        exact congrArg (fun z : facetSubmonoid (l := l) j =>
          AddMonoidAlgebra.single z (1 : K)) (Subtype.ext (by simp))
    _ = algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨xx j + N0 • sf j, hy0⟩ : S) (1 : K))) :=
        facetAwayMap_single (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (A := A) j (⟨xx j + N0 • sf j, hy0⟩ : S)

omit [Fintype J] [DecidableEq J] in
/-- Localization away from a nonzero element of a domain is injective. -/
theorem algebraMapAway_injective (j : J) :
    Function.Injective (algebraMap A
      (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) := by
  apply IsLocalization.injective
    (M := Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
  intro y hy
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y _).mp hy
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact pow_ne_zero n (algebraMap_single_ne_zero (K := K) (A := A) (⟨sf j, hsfS j⟩ : S))

omit [Fintype J] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat (AddMonoidAlgebra K S) A] in
/-- A monomial whose exponent has facet value `1` lies in the facet prime ideal. -/
theorem algebraMap_single_mem_facetPrimeIdeal (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (j : J) (y : Fin n → ℤ) (hy : y ∈ S)
    (hyl : l j y = 1) :
    algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨y, hy⟩ : S) (1 : K)) ∈
      facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j := by
  have hcond : ∀ k, ((Pi.single j (1 : ℕ) : J → ℕ) k : ℤ) ≤ l k y := by
    intro k
    by_cases hkj : k = j
    · rw [hkj]
      simp only [Pi.single_eq_same, Nat.cast_one]
      omega
    · simp only [Pi.single_apply, ite_eq_right hkj, Nat.cast_zero]
      exact (hS y).mp hy k
  have hgen : AddMonoidAlgebra.single (⟨y, hy⟩ : S) (1 : K) ∈
      monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) := by
    rw [mem_monomialIdeal_iff (l := l) hS]
    intro z hz k
    have hz2 : z = ⟨y, hy⟩ := by
      rw [AddMonoidAlgebra.coeff_single] at hz
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
    rw [hz2]
    exact hcond k
  exact Ideal.mem_map_of_mem _ hgen

/-- Powers of a facet monomial are disjoint from every prime ideal below the facet
prime ideal. -/
theorem facetPrimeIdeal_disjoint
    (hS' : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) (hsf0' : ∀ j, l j (sf j) = 0)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime)
    (j : J) {I : Ideal A} (hI : I.IsPrime)
    (hIle : I ≤ facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j) :
    Disjoint (↑(Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) : Set A) ↑I := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have hy1' : y ∈ Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))) := hy1
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy1'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (h𝔭prime j).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hIle (by simpa using hy2)))
  · exact algebraMap_single_sf_notMem_facetPrimeIdeal (hsfS := hsfS) (hS := hS') (hsf0 := hsf0')
      h𝔭prime j ((h𝔭prime j).pow_mem_iff_mem n hn |>.mp (hIle hy2))

/-- The span of the facet prime monomial in the localization is the extension of
the facet prime ideal. -/
theorem facetPiAway_span_eq_map (j : J) :
    Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j} =
      Ideal.map (algebraMap A _)
        (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j) := by
  classical
  obtain ⟨N0, hy0, heq⟩ := facetPiAway_exists_mul_eq (K := K) (hS := hS) (hsfS := hsfS)
    (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j
  have hl : l j (xx j + N0 • sf j) = 1 := by
    simp only [map_add, map_nsmul, hxx j, hsf0 j, smul_zero, add_zero]
  have hχy0mem : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨xx j + N0 • sf j, hy0⟩ : S) (1 : K)) ∈
      facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j :=
    algebraMap_single_mem_facetPrimeIdeal (hS := hS) (A := A) j _ hy0 hl
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    have hπmem : facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j *
        (algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) ^ N0 ∈
      Ideal.map (algebraMap A _)
        (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j) := by
      rw [heq]
      exact Ideal.mem_map_of_mem _ hχy0mem
    have hunitpow : IsUnit ((algebraMap A (Localization.Away
        (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
        (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) ^ N0) :=
      (IsLocalization.Away.algebraMap_isUnit _).pow N0
    obtain ⟨U, hU⟩ := hunitpow
    have hπeq : facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j =
        ((U⁻¹ : (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))ˣ) :
            Localization.Away (algebraMap (AddMonoidAlgebra K S) A
              (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) *
          (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j *
            (algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
              (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) ^ N0) := by
      conv_rhs => rw [← hU]
      rw [← mul_assoc,
        mul_comm (((U⁻¹ : (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))ˣ) :
            Localization.Away (algebraMap (AddMonoidAlgebra K S) A
              (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))))
          (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j),
        mul_assoc, Units.inv_mul, mul_one]
    rw [hπeq]
    exact Ideal.mul_mem_left _ _ hπmem
  · rw [facetPrimeIdeal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [mem_monomialIdeal_iff (l := l) hS] at hr
    show algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A r) ∈
      Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j}
    have hrw : r = r.coeff.sum (fun x c => AddMonoidAlgebra.single x c) :=
      (AddMonoidAlgebra.sum_coeff_single r).symm
    rw [hrw]
    simp only [Finsupp.sum, map_sum]
    apply sum_mem
    intro x hx
    have hsingle : AddMonoidAlgebra.single x (r.coeff x) =
        AddMonoidAlgebra.single (0 : S) (r.coeff x) * AddMonoidAlgebra.single x (1 : K) := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hsingle, map_mul, map_mul]
    refine Ideal.mul_mem_left _ _ ?_
    obtain ⟨u, hu, _hunit⟩ := facetPiAway_dvd (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j x
    have h1 : (1 : ℤ) ≤ l j x.1 := by
      have h2 := hr x hx j
      simpa using h2
    obtain ⟨N', hN'⟩ : ∃ N', (l j x.1).toNat = N' + 1 := ⟨(l j x.1).toNat - 1, by omega⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨(facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ N' * u, ?_⟩
    rw [hu, hN', pow_succ', mul_assoc]

/-- The facet prime monomial is a prime element of the facet localization. -/
theorem facetPiAway_prime
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime)
    (j : J) :
    Prime (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) j) := by
  classical
  have hπ0 : facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) j ≠ 0 := by
    obtain ⟨N0, hy0, heq⟩ := facetPiAway_exists_mul_eq (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j
    intro h0
    rw [h0, zero_mul] at heq
    have h2 : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨xx j + N0 • sf j, hy0⟩ : S) (1 : K)) = 0 :=
      algebraMapAway_injective (K := K) (hsfS := hsfS) (A := A) j
        (by simpa using heq.symm)
    exact algebraMap_single_ne_zero (K := K) (A := A) (⟨xx j + N0 • sf j, hy0⟩ : S) h2
  have hdisj := facetPrimeIdeal_disjoint (K := K) (hsfS := hsfS) (hS' := hS) (hsf0' := hsf0) h𝔭prime j
    (h𝔭prime j) le_rfl
  have hmapprime : (Ideal.map (algebraMap A (Localization.Away
        (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))))
        (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ _ (h𝔭prime j) hdisj
  exact (Ideal.span_singleton_prime hπ0).mp
    (facetPiAway_span_eq_map (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) j ▸ hmapprime)

/-- Each facet prime ideal has height one. -/
theorem facetPrimeIdeal_height (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime)
    (j : J) :
    (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).height = 1 := by
  classical
  haveI : (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime := h𝔭prime j
  obtain ⟨N0, hy0, _heq⟩ := facetPiAway_exists_mul_eq (K := K) (hS := hS) (hsfS := hsfS)
    (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j
  have hl : l j (xx j + N0 • sf j) = 1 := by
    simp only [map_add, map_nsmul, hxx j, hsf0 j, smul_zero, add_zero]
  have hmem : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨xx j + N0 • sf j, hy0⟩ : S) (1 : K)) ∈
      facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j :=
    algebraMap_single_mem_facetPrimeIdeal (hS := hS) (A := A) j _ hy0 hl
  have hne : facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmem
    simp only [Ideal.mem_bot] at hmem
    exact algebraMap_single_ne_zero (K := K) (A := A) (⟨xx j + N0 • sf j, hy0⟩ : S) hmem
  have hht0 : (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).height ≠ 0 :=
    fun h => hne (Ideal.height_eq_zero_iff_eq_bot.mp h)
  obtain ⟨Q, hQle, hQprime, hQht⟩ :=
    Ideal.exists_le_isPrime_height_eq_one
      (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j) hht0
  haveI : Q.IsPrime := hQprime
  have hdisjQ := facetPrimeIdeal_disjoint (K := K) (hsfS := hsfS) (hS' := hS) (hsf0' := hsf0) h𝔭prime j
    hQprime hQle
  have hmapQprime : (Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hQprime hdisjQ
  haveI : (Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q).IsPrime := hmapQprime
  have hmapQne : Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q ≠ ⊥ := by
    intro hbot
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hQht
    obtain ⟨a, haQ, ha0⟩ : ∃ a ∈ Q, a ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hQne (le_antisymm (fun a ha => Ideal.mem_bot.mpr (hcon a ha)) bot_le)
    have hmem2 : algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) a ∈ Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q :=
      Ideal.mem_map_of_mem _ haQ
    rw [hbot] at hmem2
    simp only [Ideal.mem_bot] at hmem2
    exact ha0 (algebraMapAway_injective (K := K) (hsfS := hsfS) (A := A) j
      (by simpa using hmem2))
  have hπ0 : facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) j ≠ 0 := by
    intro h0
    have hprime := facetPiAway_prime (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) h𝔭prime j
    exact hprime.ne_zero h0
  have hhtspan : (Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j}).height ≤ 1 := by
    have hprime : (Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j}).IsPrime :=
      (Ideal.span_singleton_prime hπ0).mpr
        (facetPiAway_prime (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) h𝔭prime j)
    haveI := hprime
    have hmem : Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j} ∈
        (Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j}).minimalPrimes :=
      ⟨⟨hprime, le_rfl⟩, fun q hq1 _hq2 => hq1.2⟩
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmem
  have hmapQeq : Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q =
      Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j} := by
    have hle : Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q ≤
        Ideal.span {facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j} := by
      rw [facetPiAway_span_eq_map (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) j]
      exact Ideal.map_mono hQle
    haveI : IsDomain (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) :=
      Localization.Away.isDomain
        (algebraMap_single_ne_zero (K := K) (A := A) (⟨sf j, hsfS j⟩ : S))
    have hnotmin : Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q ∉
        minimalPrimes (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) := by
      intro hmem
      have h0 : (Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q).height = 0 :=
        Ideal.height_eq_zero_iff.mpr hmem
      have hbot : Ideal.map (algebraMap A (Localization.Away (algebraMap (AddMonoidAlgebra K S) A (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))) Q = ⊥ :=
        Ideal.height_eq_zero_iff_eq_bot.mp h0
      exact hmapQne hbot
    exact Ideal.eq_of_le_of_height_le_one hnotmin hle hhtspan
  have hQeq : Q = facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j := by
    have h1 := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
      (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) hQprime hdisjQ
    have hdisj := facetPrimeIdeal_disjoint (K := K) (hsfS := hsfS) (hS' := hS) (hsf0' := hsf0) h𝔭prime j
      (h𝔭prime j) le_rfl
    have h2 := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))))
      (Localization.Away (algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K)))) (h𝔭prime j) hdisj
    rw [← h1, ← h2, hmapQeq,
      facetPiAway_span_eq_map (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
        (hsfpos := hsfpos) (hxx := hxx) (A := A) j]
  rw [← hQeq]
  exact hQht

/-- A finite product of monomials is the monomial of the sum of exponents. -/
theorem prod_single_eq_single_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → S) :
    ∏ j ∈ s, AddMonoidAlgebra.single (m j) (1 : K) =
      AddMonoidAlgebra.single (∑ j ∈ s, m j) (1 : K) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact (single_zero_one_eq_one (K := K)).symm
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      AddMonoidAlgebra.single_mul_single, mul_one]

omit [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat (AddMonoidAlgebra K S) A] in
/-- Every prime ideal containing a monomial contains a facet prime ideal. -/
theorem exists_facetPrimeIdeal_le_of_mem (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (q : Ideal A) (hq : q.IsPrime) (t : Fin n → ℤ) (ht : t ∈ S)
    (htq : algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨t, ht⟩ : S) (1 : K)) ∈ q) :
    ∃ j, facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j ≤ q := by
  classical
  by_contra hcon
  push Not at hcon
  have hm : ∀ j, ∃ x, ∃ hx : x ∈ S, 0 < l j x ∧
      algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K)) ∉ q := by
    intro j
    by_contra hj
    push Not at hj
    apply hcon j
    show Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
        (monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1)) ≤ q
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [mem_monomialIdeal_iff (l := l) hS] at hr
    show algebraMap (AddMonoidAlgebra K S) A r ∈ q
    have hrw : r = r.coeff.sum (fun x c => AddMonoidAlgebra.single x c) :=
      (AddMonoidAlgebra.sum_coeff_single r).symm
    rw [hrw]
    simp only [Finsupp.sum, map_sum]
    apply sum_mem
    intro x hx
    have hsingle : AddMonoidAlgebra.single x (r.coeff x) =
        AddMonoidAlgebra.single (0 : S) (r.coeff x) * AddMonoidAlgebra.single x (1 : K) := by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hsingle, map_mul]
    refine Ideal.mul_mem_left _ _ ?_
    exact hj x.1 x.2 (by
      have h1 := hr x hx j
      simp only [Pi.single_eq_same, Nat.cast_one] at h1
      omega)
  choose m hmS hmpos hmnot using hm
  set M : Fin n → ℤ := ∑ j, m j with hMdef
  have hMmem : M ∈ S := sum_mem fun j _ => hmS j
  set N : ℕ := ∑ k', (l k' t).natAbs with hNdef
  have hdiff : N • M - t ∈ S := by
    rw [hS]
    intro k
    have hMsum : l k M = ∑ j, l k (m j) := map_sum (l k) m Finset.univ
    have hlkM : (N : ℤ) * (l k (m k)) ≤ (N : ℤ) * (l k M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hMsum]
      exact Finset.single_le_sum (f := fun j => l k (m j))
        (fun j _ => (hS _).mp (hmS j) k) (Finset.mem_univ k)
    have hlk1 : (1 : ℤ) ≤ l k (m k) := hmpos k
    have hY : (N : ℤ) ≤ (N : ℤ) * (l k (m k)) := by
      calc (N : ℤ) = (N : ℤ) * 1 := (mul_one _).symm
        _ ≤ (N : ℤ) * (l k (m k)) := mul_le_mul_of_nonneg_left hlk1 (by positivity)
    have hNge : ((l k t).natAbs : ℤ) ≤ (N : ℤ) := by
      have hle := Finset.single_le_sum (f := fun k' => (l k' t).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
      exact_mod_cast hle
    have hle2 : l k t ≤ ((l k t).natAbs : ℤ) := by omega
    have hval : l k (N • M - t) = (N : ℤ) * (l k M) - l k t := by
      rw [map_sub, map_nsmul, nsmul_eq_mul]
    rw [hval]
    omega
  have hNMmem_all : ∀ N : ℕ, N • M ∈ S := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      exact add_mem ih hMmem
  have hNMmem : N • M ∈ S := hNMmem_all N
  have hχdiff : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨N • M - t, hdiff⟩ : S) (1 : K)) *
      algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨t, ht⟩ : S) (1 : K)) =
    (∏ j, algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K))) ^ N := by
    have h1 : (AddMonoidAlgebra.single (⟨N • M - t, hdiff⟩ : S) (1 : K) :
          AddMonoidAlgebra K S) *
        AddMonoidAlgebra.single (⟨t, ht⟩ : S) (1 : K) =
      AddMonoidAlgebra.single (⟨N • M, hNMmem⟩ : S) (1 : K) := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      exact Subtype.ext (by
        change (N • M - t) + t = N • M
        rw [sub_add_cancel])
    have h2 : (AddMonoidAlgebra.single (⟨N • M, hNMmem⟩ : S) (1 : K) :
          AddMonoidAlgebra K S) =
        (∏ j, AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K)) ^ N := by
      calc (AddMonoidAlgebra.single (⟨N • M, hNMmem⟩ : S) (1 : K) :
            AddMonoidAlgebra K S)
          = AddMonoidAlgebra.single (N • (∑ j, (⟨m j, hmS j⟩ : S))) (1 : K) := by
            congr 1
            exact Subtype.ext (by simp [hMdef])
        _ = (AddMonoidAlgebra.single (∑ j, (⟨m j, hmS j⟩ : S)) (1 : K)) ^ N := by
            rw [AddMonoidAlgebra.single_pow, one_pow]
        _ = (∏ j, AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K)) ^ N := by
            rw [prod_single_eq_single_sum]
    calc algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨N • M - t, hdiff⟩ : S) (1 : K)) *
        algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨t, ht⟩ : S) (1 : K))
        = algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨N • M, hNMmem⟩ : S) (1 : K)) := by
          rw [← map_mul, h1]
      _ = (∏ j, algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K))) ^ N := by
          rw [h2, map_pow, map_prod]
  have hprod_notin : (∏ j, algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K))) ∉ q := by
    have hgen : ∀ s : Finset J, (∏ j ∈ s, algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K))) ∉ q := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.prod_empty]
        exact fun h1 => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hmem
        rcases (hq.mul_mem_iff_mem_or_mem).mp hmem with h | h
        · exact hmnot a h
        · exact ih h
    exact hgen Finset.univ
  have hpow_notin : (∏ j, algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨m j, hmS j⟩ : S) (1 : K))) ^ N ∉ q := by
    intro hmem
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr (by rw [hN0] at hmem; simpa using hmem))
    · exact hprod_notin ((hq.pow_mem_iff_mem N hNpos).mp hmem)
  have hmem : algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨N • M - t, hdiff⟩ : S) (1 : K)) *
      algebraMap (AddMonoidAlgebra K S) A
        (AddMonoidAlgebra.single (⟨t, ht⟩ : S) (1 : K)) ∈ q :=
    Ideal.mul_mem_left _ _ htq
  exact hpow_notin (hχdiff ▸ hmem)

/-- A divisor of a monomial in a flat algebra over a monoid algebra is a unit times
a monomial, under the facet prime hypotheses. -/
theorem exists_unit_mul_monomial_of_flat (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    (h𝔭prime : ∀ j, (facetPrimeIdeal (K := K) (l := l) (S := S) (A := A) j).IsPrime)
    {t : Fin n → ℤ} (ht : t ∈ S) {f : A}
    (hf : f ∣ algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨t, ht⟩ : S) (1 : K))) :
    ∃ x, ∃ hx : x ∈ S, ∃ u : Aˣ, f = (u : A) * algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K)) := by
  classical
  have hχfact : ∀ j, ∀ x, ∀ hx : x ∈ S,
      ∃ u : Localization.Away (algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨sf j, hsfS j⟩ : S) (1 : K))),
        algebraMap A _ (algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K))) =
          (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ (l j x).toNat * u ∧
        ¬ facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (hxx := hxx) (A := A) j ∣ u := by
    intro j x hx
    obtain ⟨u, hu, hunit⟩ := facetPiAway_dvd (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) j (⟨x, hx⟩ : S)
    exact ⟨u, hu, fun hdvd => (facetPiAway_prime (K := K) (hS := hS) (hsfS := hsfS)
      (hsf0 := hsf0) (hsfpos := hsfpos) (hxx := hxx) (A := A) h𝔭prime j).not_isUnit
      (isUnit_of_dvd_unit hdvd hunit)⟩
  have hmapI : ∀ b : J → ℕ, Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
        (monomialIdeal (K := K) (l := l) (S := S) b) =
      ⨅ j, Ideal.comap (algebraMap A _)
        (Ideal.span {(facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ (b j)}) := by
    intro b
    have huniv1 : (⨅ j, Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
          (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)})) =
        Finset.univ.inf (fun j => Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
          (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)})) := by
      simp [Finset.inf_eq_iInf]
    have huniv2 : (⨅ j, Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
          (Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
              (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
            (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)}))) =
        Finset.univ.inf (fun j => Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
          (Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
              (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
            (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)}))) := by
      simp [Finset.inf_eq_iInf]
    rw [monomialIdeal_eq_iInf_comap (l := l) hS hxx, huniv1,
      Stacks.Ideal.map_finsetInf_of_flat, ← huniv2]
    apply iInf_congr
    intro j
    calc Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
          (Ideal.comap (AddMonoidAlgebra.mapDomainRingHom K
              (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
            (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)}))
        = Ideal.comap (algebraMap A _)
            (Ideal.map (facetAwayMap (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
              (hsfpos := hsfpos) (A := A) j)
              (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)})) :=
          facetPrimeIdeal_eq_comap_map (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
            (hsfpos := hsfpos) (A := A) j _
      _ = Ideal.comap (algebraMap A _)
            (Ideal.span {(facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
              (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ (b j)}) := by
          congr 1
          simp [Ideal.map_span, facetPiAway]
  have hflat : ∀ (b : J → ℕ) (a : A),
      (∀ j, (facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
          (hsfpos := hsfpos) (hxx := hxx) (A := A) j) ^ (b j) ∣
        algebraMap A _ a) →
      a ∈ Ideal.span {y : A | ∃ x, ∃ hx : x ∈ S, (∀ j, (b j : ℤ) ≤ l j x) ∧
        y = algebraMap (AddMonoidAlgebra K S) A
          (AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K))} := by
    intro b a hdvd
    have hmem : a ∈ Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
        (monomialIdeal (K := K) (l := l) (S := S) b) := by
      rw [hmapI b, Ideal.mem_iInf]
      intro j
      exact Ideal.mem_span_singleton.mpr (hdvd j)
    have hspan_eq : Ideal.map (algebraMap (AddMonoidAlgebra K S) A)
          (monomialIdeal (K := K) (l := l) (S := S) b) =
        Ideal.span {y : A | ∃ x, ∃ hx : x ∈ S, (∀ j, (b j : ℤ) ≤ l j x) ∧
          y = algebraMap (AddMonoidAlgebra K S) A
            (AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K))} := by
      rw [monomialIdeal_eq_span, Ideal.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, hxcond, rfl⟩, rfl⟩
        exact ⟨x, hx, hxcond, rfl⟩
      · rintro ⟨x, hx, hxcond, rfl⟩
        exact ⟨AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K), ⟨x, hx, hxcond, rfl⟩, rfl⟩
    rwa [hspan_eq] at hmem
  exact exists_unit_mul_monomial_of_dvd_monomial (l := l) hS
    (χ := fun x hx => algebraMap (AddMonoidAlgebra K S) A
      (AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K)))
    (fun x hx => algebraMap_single_ne_zero (K := K) (A := A) (⟨x, hx⟩ : S))
    (𝔭 := facetPrimeIdeal (K := K) (l := l) (S := S) (A := A)) h𝔭prime
    (fun j => facetPrimeIdeal_height (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) h𝔭prime j)
    (s := sf) hsfS
    (π := fun j => facetPiAway (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) j)
    (fun j => facetPiAway_prime (K := K) (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) h𝔭prime j)
    (fun j a => mem_facetPrimeIdeal_iff (hS := hS) (hsfS := hsfS) (hsf0 := hsf0)
      (hsfpos := hsfpos) (hxx := hxx) (A := A) j a)
    (fun j x hx => hχfact j x hx)
    (fun q hq t ht htq => exists_facetPrimeIdeal_le_of_mem (hS := hS) (A := A) q hq t ht htq)
    hflat ht hf

end FacetFlat

end HodgeAtoms
