module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] {n : ℕ} {J : Type*} {l : J → (Fin n → ℤ) →+ ℤ}

/-- The monomial at the zero exponent with coefficient `1` is the unit of a monoid
algebra. -/
theorem single_zero_one_eq_one {G : Type*} [AddMonoid G] :
    (AddMonoidAlgebra.single (0 : G) (1 : K) : AddMonoidAlgebra K G) = 1 := by
  ext g
  by_cases hg : g = 0
  · subst hg
    simp [AddMonoidAlgebra.coeff_one_zero]
  · have h1 : (1 : AddMonoidAlgebra K G).coeff g = 0 := by
      rw [← Finsupp.notMem_support_iff, AddMonoidAlgebra.support_coeff_one]
      simp [hg]
    simp [h1, hg]

/-- The facet submonoid cut out by one linear form: exponents `x` in `ℤ ^ n` with
`0 ≤ l j x`. -/
def facetSubmonoid (j : J) : AddSubmonoid (Fin n → ℤ) where
  carrier := {x | 0 ≤ l j x}
  add_mem' := by
    intro a b ha hb
    show 0 ≤ l j (a + b)
    rw [map_add]
    exact add_nonneg ha hb
  zero_mem' := by simp

/-- The face submonoid cut out by one linear form: exponents `x` in `ℤ ^ n` with
`l j x = 0`. -/
def faceSubmonoid (j : J) : AddSubmonoid (Fin n → ℤ) :=
  AddSubmonoid.comap (l j) ⊥

/-- Membership in the facet submonoid is the inequality `0 ≤ l j x`. -/
theorem mem_facetSubmonoid {j : J} {x : Fin n → ℤ} :
    x ∈ facetSubmonoid (l := l) j ↔ 0 ≤ l j x :=
  Iff.rfl

/-- Membership in the face submonoid is the equality `l j x = 0`. -/
theorem mem_faceSubmonoid {j : J} {x : Fin n → ℤ} :
    x ∈ faceSubmonoid (l := l) j ↔ l j x = 0 := by
  simp [faceSubmonoid]

/-- The face map on a monoid algebra: a monomial whose exponent lies on the face
`l j x = 0` is sent to the same monomial in the face monoid algebra, and every other
monomial is sent to `0`. -/
noncomputable def faceMap (j : J) (T : AddSubmonoid (Fin n → ℤ)) (hT : ∀ x ∈ T, 0 ≤ l j x) :
    AddMonoidAlgebra K T →ₐ[K] AddMonoidAlgebra K (faceSubmonoid (l := l) j) :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId K _)
    { toFun := fun x =>
        if h : l j (Multiplicative.toAdd x).1 = 0 then
          AddMonoidAlgebra.single
            ⟨(Multiplicative.toAdd x).1, (mem_faceSubmonoid (l := l)).mpr h⟩ 1
        else 0
      map_one' := by
        simp only [toAdd_one, AddSubmonoid.coe_zero, map_zero]
        rw [dite_eq_left trivial]
        have h0 : (⟨(0 : Fin n → ℤ), (mem_faceSubmonoid (l := l)).mpr (map_zero (l j))⟩ :
            faceSubmonoid (l := l) j) = 0 := Subtype.ext rfl
        rw [h0]
        exact single_zero_one_eq_one
      map_mul' := by
        intro x y
        simp only [toAdd_mul, AddSubmonoid.coe_add, map_add]
        by_cases hx : l j (Multiplicative.toAdd x).1 = 0 <;>
          by_cases hy : l j (Multiplicative.toAdd y).1 = 0
        · rw [dite_eq_left (by simp only [hx, hy, add_zero]), dite_eq_left hx, dite_eq_left hy,
            AddMonoidAlgebra.single_mul_single]
          have hsub : (⟨(Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1,
                (mem_faceSubmonoid (l := l)).mpr (by simp only [map_add, hx, hy, add_zero])⟩ :
              faceSubmonoid (l := l) j) =
              ⟨(Multiplicative.toAdd x).1, (mem_faceSubmonoid (l := l)).mpr hx⟩ +
                ⟨(Multiplicative.toAdd y).1, (mem_faceSubmonoid (l := l)).mpr hy⟩ :=
            Subtype.ext rfl
          rw [hsub, mul_one]
        · have hy0 : 0 ≤ l j (Multiplicative.toAdd y).1 :=
            hT _ (Multiplicative.toAdd y).2
          have hxy : l j (Multiplicative.toAdd x).1 + l j (Multiplicative.toAdd y).1 ≠ 0 := by
            omega
          rw [dite_eq_right hxy, dite_eq_left hx, dite_eq_right hy, mul_zero]
        · have hx0 : 0 ≤ l j (Multiplicative.toAdd x).1 :=
            hT _ (Multiplicative.toAdd x).2
          have hxy : l j (Multiplicative.toAdd x).1 + l j (Multiplicative.toAdd y).1 ≠ 0 := by
            omega
          rw [dite_eq_right hxy, dite_eq_right hx, dite_eq_left hy, zero_mul]
        · have hx0 : 0 ≤ l j (Multiplicative.toAdd x).1 :=
            hT _ (Multiplicative.toAdd x).2
          have hy0 : 0 ≤ l j (Multiplicative.toAdd y).1 :=
            hT _ (Multiplicative.toAdd y).2
          have hxy : l j (Multiplicative.toAdd x).1 + l j (Multiplicative.toAdd y).1 ≠ 0 := by
            omega
          rw [dite_eq_right hxy, dite_eq_right hx, dite_eq_right hy, mul_zero] }
    (fun x y => by rw [Algebra.ofId_apply]; exact Algebra.commutes x _)

/-- The face map sends a monomial on the face to the corresponding monomial of the
face monoid algebra. -/
theorem faceMap_single_eq_zero {j : J} {T : AddSubmonoid (Fin n → ℤ)}
    (hT : ∀ x ∈ T, 0 ≤ l j x) {x : T} (hx : l j x.1 = 0) (c : K) :
    faceMap (l := l) j T hT (AddMonoidAlgebra.single x c) =
      AddMonoidAlgebra.single ⟨x.1, (mem_faceSubmonoid (l := l)).mpr hx⟩ c := by
  classical
  simp only [faceMap, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
  change algebraMap K (AddMonoidAlgebra K (faceSubmonoid (l := l) j)) c *
      (if h : l j x.1 = 0 then
        AddMonoidAlgebra.single
          (⟨x.1, (mem_faceSubmonoid (l := l)).mpr h⟩ : faceSubmonoid (l := l) j) 1 else 0) =
    AddMonoidAlgebra.single
      (⟨x.1, (mem_faceSubmonoid (l := l)).mpr hx⟩ : faceSubmonoid (l := l) j) c
  rw [dite_eq_left hx, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The face map sends a monomial off the face to zero. -/
theorem faceMap_single_ne_zero {j : J} {T : AddSubmonoid (Fin n → ℤ)}
    (hT : ∀ x ∈ T, 0 ≤ l j x) {x : T} (hx : l j x.1 ≠ 0) (c : K) :
    faceMap (l := l) j T hT (AddMonoidAlgebra.single x c) = 0 := by
  classical
  simp only [faceMap, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
  change algebraMap K (AddMonoidAlgebra K (faceSubmonoid (l := l) j)) c *
      (if h : l j x.1 = 0 then
        AddMonoidAlgebra.single
          (⟨x.1, (mem_faceSubmonoid (l := l)).mpr h⟩ : faceSubmonoid (l := l) j) 1 else 0) = 0
  rw [dite_eq_right hx, mul_zero]

/-- An element of a monoid algebra is killed by the face map if and only if every
exponent in its support lies off the face. -/
theorem faceMap_eq_zero_iff {j : J} {T : AddSubmonoid (Fin n → ℤ)}
    (hT : ∀ x ∈ T, 0 ≤ l j x) {r : AddMonoidAlgebra K T} :
    faceMap (l := l) j T hT r = 0 ↔ ∀ x ∈ r.coeff.support, l j x.1 ≠ 0 := by
  classical
  have hsum : faceMap (l := l) j T hT r =
      r.coeff.sum (fun x c => faceMap (l := l) j T hT (AddMonoidAlgebra.single x c)) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
    simp only [Finsupp.sum, map_sum]
  have hcoeff_sum : ∀ (s : Finset T) (f : T → AddMonoidAlgebra K (faceSubmonoid (l := l) j))
      (z : faceSubmonoid (l := l) j),
      (∑ y ∈ s, f y).coeff z = ∑ y ∈ s, (f y).coeff z := by
    intro s f z
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  constructor
  · intro h0 x hx hx0
    have hcoeff : (faceMap (l := l) j T hT r).coeff
        ⟨x.1, (mem_faceSubmonoid (l := l)).mpr hx0⟩ = r.coeff x := by
      rw [hsum]
      simp only [Finsupp.sum]
      rw [hcoeff_sum]
      have hfx : (faceMap (l := l) j T hT (AddMonoidAlgebra.single x (r.coeff x))).coeff
          ⟨x.1, (mem_faceSubmonoid (l := l)).mpr hx0⟩ = r.coeff x := by
        rw [faceMap_single_eq_zero (l := l) hT hx0, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, ite_eq_left rfl]
      refine (Finset.sum_eq_single_of_mem x hx ?_).trans hfx
      · intro y _hy hyx
        by_cases hy0 : l j y.1 = 0
        · rw [faceMap_single_eq_zero (l := l) hT hy0]
          have hne : (⟨y.1, (mem_faceSubmonoid (l := l)).mpr hy0⟩ :
              faceSubmonoid (l := l) j) ≠
              ⟨x.1, (mem_faceSubmonoid (l := l)).mpr hx0⟩ :=
            fun h => hyx (Subtype.ext (by simpa using congrArg Subtype.val h))
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
        · rw [faceMap_single_ne_zero (l := l) hT hy0]
          simp
    rw [h0] at hcoeff
    simp at hcoeff
    exact (Finsupp.mem_support_iff).mp hx hcoeff.symm
  · intro hne
    rw [hsum]
    simp only [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro y hy
    exact faceMap_single_ne_zero (l := l) hT (hne y hy) _

/-- Coefficients of a finite sum in a monoid algebra are the sum of coefficients. -/
theorem coeff_finset_sum_apply {ι G : Type*} [AddMonoid G] [DecidableEq ι] (s : Finset ι)
    (f : ι → AddMonoidAlgebra K G) (z : G) :
    (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- The prime monomial of a facet: the monomial of an exponent `xx` with
`l j xx = 1`, viewed in the facet monoid algebra. -/
noncomputable def facetPi (j : J) {xx : Fin n → ℤ} (hxx : l j xx = 1) :
    AddMonoidAlgebra K (facetSubmonoid (l := l) j) :=
  AddMonoidAlgebra.single ⟨xx, (mem_facetSubmonoid (l := l)).mpr (by omega)⟩ (1 : K)

/-- The facet prime monomial is the monomial of its exponent. -/
theorem facetPi_eq_single {j : J} {xx : Fin n → ℤ} (hxx : l j xx = 1) :
    facetPi (K := K) (l := l) j hxx =
      AddMonoidAlgebra.single
        ⟨xx, (mem_facetSubmonoid (l := l)).mpr (by omega)⟩ (1 : K) := by
  simp only [facetPi]

/-- The facet prime monomial is nonzero. -/
theorem facetPi_ne_zero {j : J} {xx : Fin n → ℤ} (hxx : l j xx = 1) :
    facetPi (K := K) (l := l) j hxx ≠ 0 := by
  intro h
  have h2 := congrArg (fun z : AddMonoidAlgebra K (facetSubmonoid (l := l) j) =>
    z.coeff ⟨xx, (mem_facetSubmonoid (l := l)).mpr (by omega)⟩) h
  simp [facetPi, AddMonoidAlgebra.coeff_single] at h2

/-- Powers of the facet prime monomial are monomials. -/
theorem facetPi_pow_eq_single {j : J} {xx : Fin n → ℤ} (hxx : l j xx = 1) (b : ℕ) :
    (facetPi (K := K) (l := l) j hxx) ^ b =
      AddMonoidAlgebra.single
        (⟨b • xx, (mem_facetSubmonoid (l := l)).mpr (by rw [map_nsmul, hxx, nsmul_eq_mul, mul_one]; omega)⟩ :
          facetSubmonoid (l := l) j) (1 : K) := by
  rw [facetPi, AddMonoidAlgebra.single_pow, one_pow]
  congr 1

/-- In the facet monoid algebra, an element whose exponents all satisfy
`b ≤ l j x` is divisible by the `b`-th power of the facet prime monomial. -/
theorem facetPi_pow_mul_eq_of_le {j : J} {xx : Fin n → ℤ} (hxx : l j xx = 1) {b : ℕ}
    {r : AddMonoidAlgebra K (facetSubmonoid (l := l) j)}
    (hr : ∀ x ∈ r.coeff.support, (b : ℤ) ≤ l j x.1) :
    ∃ w, (facetPi (l := l) j hxx) ^ b * w = r := by
  classical
  refine ⟨r.coeff.sum (fun x c =>
    if h : (b : ℤ) ≤ l j x.1 then
      AddMonoidAlgebra.single
        (⟨x.1 - b • xx, (mem_facetSubmonoid (l := l)).mpr (by
          rw [map_sub, map_nsmul, hxx, nsmul_eq_mul, mul_one]; omega)⟩ :
          facetSubmonoid (l := l) j) c
    else 0), ?_⟩
  rw [facetPi_pow_eq_single hxx b]
  have hsum : AddMonoidAlgebra.single
        (⟨b • xx, (mem_facetSubmonoid (l := l)).mpr (by rw [map_nsmul, hxx, nsmul_eq_mul, mul_one]; omega)⟩ :
          facetSubmonoid (l := l) j) (1 : K) *
      (r.coeff.sum (fun x c =>
        if h : (b : ℤ) ≤ l j x.1 then
          AddMonoidAlgebra.single
            (⟨x.1 - b • xx, (mem_facetSubmonoid (l := l)).mpr (by
              rw [map_sub, map_nsmul, hxx, nsmul_eq_mul, mul_one]; omega)⟩ :
              facetSubmonoid (l := l) j) c
        else 0)) =
      ∑ x ∈ r.coeff.support, AddMonoidAlgebra.single x (r.coeff x) := by
    simp only [Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [dite_eq_left (hr x hx), AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    exact Subtype.ext (by rw [AddSubmonoid.coe_add, add_comm, sub_add_cancel])
  rw [hsum]
  exact AddMonoidAlgebra.sum_coeff_single r

/-- The facet prime monomial is a prime element of the facet monoid algebra. -/
theorem facetPi_prime {j : J} {xx : Fin n → ℤ} (hxx : l j xx = 1) :
    Prime (facetPi (K := K) (l := l) j hxx) := by
  classical
  haveI : IsDomain (AddMonoidAlgebra K (faceSubmonoid (l := l) j)) :=
    torsionFreeAddMonoidAlgebraIsDomain _ _
  have hspan : Ideal.span {facetPi (l := l) j hxx} =
      RingHom.ker (faceMap (K := K) (l := l) j (facetSubmonoid (l := l) j)
        (fun x hx => (mem_facetSubmonoid (l := l)).mp hx)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y (rfl : y ∈ ({facetPi (l := l) j hxx} : Set _))
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact faceMap_single_ne_zero (l := l) _ (by simp [hxx]) 1
    · intro r hr
      simp only [RingHom.mem_ker] at hr
      have hsupp := (faceMap_eq_zero_iff (l := l)
        (fun x hx => (mem_facetSubmonoid (l := l)).mp hx)).mp hr
      obtain ⟨w, hw⟩ := facetPi_pow_mul_eq_of_le (l := l) hxx (b := 1) (r := r)
        (fun x hx => by
          have h1 := hsupp x hx
          have h2 : 0 ≤ l j x.1 := (mem_facetSubmonoid (l := l)).mp x.2
          omega)
      rw [pow_one] at hw
      exact Ideal.mem_span_singleton.mpr ⟨w, hw.symm⟩
  exact (Ideal.span_singleton_prime (facetPi_ne_zero hxx)).mp
    (hspan ▸ RingHom.ker_isPrime _)

/-- Divisibility by a power of the facet prime monomial is detected exponent by
exponent in the facet monoid algebra. -/
theorem facetPi_pow_dvd_iff {j : J} {xx : Fin n → ℤ} (hxx : l j xx = 1) {b : ℕ}
    {r : AddMonoidAlgebra K (facetSubmonoid (l := l) j)} :
    (facetPi (l := l) j hxx) ^ b ∣ r ↔
      ∀ x ∈ r.coeff.support, (b : ℤ) ≤ l j x.1 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ x hx
    rw [facetPi_pow_eq_single hxx b] at hx
    obtain ⟨m, _hm, hxm⟩ := Finset.mem_image.mp
      (AddMonoidAlgebra.support_coeff_single_mul_subset w (1 : K)
        (⟨b • xx, (mem_facetSubmonoid (l := l)).mpr (by rw [map_nsmul, hxx, nsmul_eq_mul, mul_one]; omega)⟩ :
          facetSubmonoid (l := l) j) hx)
    have hval : l j x.1 = (b : ℤ) + l j m.1 := by
      rw [← hxm]
      change l j (b • xx + m.1) = (b : ℤ) + l j m.1
      rw [map_add, map_nsmul, hxx, nsmul_eq_mul, mul_one]
    have hm0 : 0 ≤ l j m.1 := (mem_facetSubmonoid (l := l)).mp m.2
    omega
  · intro hr
    obtain ⟨w, hw⟩ := facetPi_pow_mul_eq_of_le (l := l) hxx hr
    exact ⟨w, hw.symm⟩

/-- A submonoid cut out by all linear forms `l k` is contained in each facet
submonoid. -/
theorem facetSubmonoid_le {S : AddSubmonoid (Fin n → ℤ)}
    (hS : ∀ x, x ∈ S ↔ ∀ k, 0 ≤ l k x) (j : J) :
    S ≤ facetSubmonoid (l := l) j := by
  intro x hx
  exact (mem_facetSubmonoid (l := l)).mpr ((hS x).mp hx j)

/-- Translating exponents of a facet by a large multiple of a facet-interior
exponent `s` lands in `S`, uniformly over a finite set of exponents. -/
theorem facet_common_uniform {j : J} {S : AddSubmonoid (Fin n → ℤ)} [Fintype J]
    (hS : ∀ x, x ∈ S ↔ ∀ k, 0 ≤ l k x) {s : Fin n → ℤ} (hs0 : l j s = 0)
    (hspos : ∀ k, k ≠ j → 0 < l k s) (T : Finset (Fin n → ℤ)) :
    ∃ N : ℕ, ∀ y ∈ T, 0 ≤ l j y → y + N • s ∈ S := by
  classical
  refine ⟨∑ y ∈ T, ∑ k, (l k y).natAbs, fun y hy hyj => ?_⟩
  rw [hS]
  intro k
  have hval : l k (y + (∑ y' ∈ T, ∑ k', (l k' y').natAbs) • s) =
      l k y + ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) * l k s := by
    rw [map_add, map_nsmul, nsmul_eq_mul]
  rw [hval]
  by_cases hkj : k = j
  · subst hkj
    rw [hs0, mul_zero, add_zero]
    exact hyj
  · have hle1 : (l k y).natAbs ≤ ∑ y' ∈ T, ∑ k', (l k' y').natAbs := by
      calc (l k y).natAbs ≤ ∑ k', (l k' y).natAbs :=
            Finset.single_le_sum (f := fun k' => (l k' y).natAbs)
              (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
        _ ≤ ∑ y' ∈ T, ∑ k', (l k' y').natAbs :=
            Finset.single_le_sum (f := fun y' => ∑ k', (l k' y').natAbs)
              (fun i _ => Nat.zero_le _) hy
    have hge : ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) ≤
        ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) * l k s := by
      have hs1 : (1 : ℤ) ≤ l k s := hspos k hkj
      calc ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) =
            ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) * 1 := (mul_one _).symm
        _ ≤ ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) * l k s :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
    have hle2 : l k y ≤ ((l k y).natAbs : ℤ) := by omega
    have hle3 : ((l k y).natAbs : ℤ) ≤
        ((∑ y' ∈ T, ∑ k', (l k' y').natAbs : ℕ) : ℤ) := by exact_mod_cast hle1
    omega

/-- The facet monoid algebra is the localization of the monoid algebra of `S` away
from a facet-interior monomial: every exponent of the facet is translated into `S`
by a multiple of the facet-interior exponent. -/
theorem facet_isLocalization {j : J} {S : AddSubmonoid (Fin n → ℤ)}
    (hS : ∀ x, x ∈ S ↔ ∀ k, 0 ≤ l k x) {s : Fin n → ℤ} (hsS : s ∈ S) (hs0 : l j s = 0)
    (hspos : ∀ k, k ≠ j → 0 < l k s) [Fintype J]
    [Algebra (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j))]
    (hmap : ∀ (x : S) (c : K),
      algebraMap (AddMonoidAlgebra K S) (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          (AddMonoidAlgebra.single x c) =
        AddMonoidAlgebra.single
          ⟨x.1, (mem_facetSubmonoid (l := l)).mpr ((hS x.1).mp x.2 j)⟩ c) :
    IsLocalization (Submonoid.powers (AddMonoidAlgebra.single (⟨s, hsS⟩ : S) (1 : K)))
      (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) := by
  classical
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff y.1 _).mp y.2
    rw [← hm, map_pow]
    apply IsUnit.pow
    rw [hmap ⟨s, hsS⟩ 1]
    have hprod : AddMonoidAlgebra.single
          (⟨s, (mem_facetSubmonoid (l := l)).mpr ((hS s).mp hsS j)⟩ :
            facetSubmonoid (l := l) j) (1 : K) *
        AddMonoidAlgebra.single
          (⟨-s, (mem_facetSubmonoid (l := l)).mpr (by simp [hs0])⟩ :
            facetSubmonoid (l := l) j) (1 : K) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single]
      have hsub : (⟨s, (mem_facetSubmonoid (l := l)).mpr ((hS s).mp hsS j)⟩ :
            facetSubmonoid (l := l) j) +
          ⟨-s, (mem_facetSubmonoid (l := l)).mpr (by simp [hs0])⟩ = 0 :=
        Subtype.ext (add_neg_cancel s)
      rw [hsub, mul_one]
      exact single_zero_one_eq_one
    exact ⟨Units.mkOfMulEqOne _ _ hprod, rfl⟩
  · intro z
    obtain ⟨N, hN⟩ := facet_common_uniform (l := l) hS hs0 hspos
      (Finset.image Subtype.val z.coeff.support)
    refine ⟨(z.coeff.sum (fun y c =>
      if h : y.1 + N • s ∈ S then AddMonoidAlgebra.single (⟨y.1 + N • s, h⟩ : S) c else 0),
      ⟨(AddMonoidAlgebra.single (⟨s, hsS⟩ : S) (1 : K)) ^ N, (Submonoid.mem_powers_iff _ _).mpr ⟨N, rfl⟩⟩), ?_⟩
    have hmap_pow : algebraMap (AddMonoidAlgebra K S)
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          ((AddMonoidAlgebra.single (⟨s, hsS⟩ : S) (1 : K)) ^ N) =
        AddMonoidAlgebra.single
          (⟨N • s, (mem_facetSubmonoid (l := l)).mpr (by
            rw [map_nsmul, hs0, nsmul_eq_mul, mul_zero])⟩ :
            facetSubmonoid (l := l) j) (1 : K) := by
      rw [map_pow, hmap ⟨s, hsS⟩ 1, AddMonoidAlgebra.single_pow, one_pow]
      congr 1
    have halg : algebraMap (AddMonoidAlgebra K S)
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          (z.coeff.sum (fun y c =>
            if h : y.1 + N • s ∈ S then AddMonoidAlgebra.single ⟨y.1 + N • s, h⟩ c
            else 0)) =
        z.coeff.sum (fun y c => algebraMap (AddMonoidAlgebra K S)
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
          (if h : y.1 + N • s ∈ S then AddMonoidAlgebra.single ⟨y.1 + N • s, h⟩ c
            else 0)) := by
      simp only [Finsupp.sum, map_sum]
    dsimp only
    rw [hmap_pow, halg, mul_comm]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z]
    simp only [Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have hyS : y.1 + N • s ∈ S :=
      hN y.1 (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        ((mem_facetSubmonoid (l := l)).mp y.2)
    rw [dite_eq_left hyS, hmap, AddMonoidAlgebra.single_mul_single,
      one_mul]
    congr 1
    exact Subtype.ext (by rw [AddSubmonoid.coe_add, add_comm])
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    have hcoeff : ∀ (r : AddMonoidAlgebra K S) (m : S),
        (algebraMap (AddMonoidAlgebra K S)
          (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) r).coeff
            ⟨m.1, (mem_facetSubmonoid (l := l)).mpr ((hS m.1).mp m.2 j)⟩ =
          r.coeff m := by
      intro r m
      have hsum : algebraMap (AddMonoidAlgebra K S)
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j)) r =
          r.coeff.sum (fun y c => algebraMap (AddMonoidAlgebra K S)
            (AddMonoidAlgebra K (facetSubmonoid (l := l) j))
            (AddMonoidAlgebra.single y c)) := by
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
        simp only [Finsupp.sum, map_sum]
      rw [hsum]
      simp only [Finsupp.sum]
      rw [coeff_finset_sum_apply]
      have hne : ∀ y : S, y ≠ m →
          (⟨y.1, (mem_facetSubmonoid (l := l)).mpr ((hS y.1).mp y.2 j)⟩ :
            facetSubmonoid (l := l) j) ≠
            ⟨m.1, (mem_facetSubmonoid (l := l)).mpr ((hS m.1).mp m.2 j)⟩ :=
        fun y hym hh => hym (Subtype.ext (by simpa using congrArg Subtype.val hh))
      by_cases hm : m ∈ r.coeff.support
      · refine (Finset.sum_eq_single_of_mem m hm ?_).trans ?_
        · intro y _hy hym
          rw [hmap y (r.coeff y), AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right (hne y hym)]
        · rw [hmap m (r.coeff m), AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_left rfl]
      · rw [Finset.sum_eq_zero]
        · exact ((Finsupp.notMem_support_iff).mp hm).symm
        · intro y hy
          have hym : y ≠ m := fun hh => hm (hh ▸ hy)
          rw [hmap y (r.coeff y), AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
            ite_eq_right (hne y hym)]
    ext m
    have h2 := congrArg (fun z : AddMonoidAlgebra K (facetSubmonoid (l := l) j) =>
      z.coeff ⟨m.1, (mem_facetSubmonoid (l := l)).mpr ((hS m.1).mp m.2 j)⟩) hxy
    rw [hcoeff x m, hcoeff y m] at h2
    exact h2

end HodgeAtoms
