module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_localization
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] {n : ℕ} {J : Type*} [Fintype J]
  {l : J → (Fin n → ℤ) →+ ℤ} {S : AddSubmonoid (Fin n → ℤ)}
  (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)

/-- The monomial ideal of `K[S]` cut out by exponent bounds `b`: the span of the
monomials whose exponents satisfy `b j ≤ l j x` for every `j`. -/
noncomputable def monomialIdeal (b : J → ℕ) : Ideal (AddMonoidAlgebra K S) :=
  Ideal.span {y | ∃ x, ∃ hx : x ∈ S, (∀ j, (b j : ℤ) ≤ l j x) ∧
    y = AddMonoidAlgebra.single ⟨x, hx⟩ 1}

omit [Fintype J] in
/-- A monomial ideal is the span of its monomials, by definition. -/
theorem monomialIdeal_eq_span {b : J → ℕ} :
    monomialIdeal (K := K) (l := l) (S := S) b =
      Ideal.span {y : AddMonoidAlgebra K S | ∃ x, ∃ hx : x ∈ S,
        (∀ j, (b j : ℤ) ≤ l j x) ∧ y = AddMonoidAlgebra.single (⟨x, hx⟩ : S) (1 : K)} := by
  simp only [monomialIdeal]

omit [Fintype J] in
/-- Membership in a monomial ideal is detected exponent by exponent: every exponent
in the support satisfies the bounds. -/
theorem mem_monomialIdeal_iff {b : J → ℕ} {r : AddMonoidAlgebra K S}
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) :
    r ∈ monomialIdeal (K := K) (l := l) (S := S) b ↔
      ∀ x ∈ r.coeff.support, ∀ j, (b j : ℤ) ≤ l j x.1 := by
  classical
  constructor
  · intro hr
    let T : Ideal (AddMonoidAlgebra K S) :=
      { carrier := {r | ∀ x ∈ r.coeff.support, ∀ j, (b j : ℤ) ≤ l j x.1}
        add_mem' := by
          intro a b' ha hb x hx j
          rw [AddMonoidAlgebra.coeff_add] at hx
          rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
          · exact ha x h j
          · exact hb x h j
        zero_mem' := by
          intro x hx
          simp at hx
        smul_mem' := by
          intro c r hr x hx j
          rw [smul_eq_mul] at hx
          obtain ⟨u, hu, v, hv, huv⟩ :=
            Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset c r hx)
          have hval : l j x.1 = l j u.1 + l j v.1 := by
            rw [← huv]
            simp [AddSubmonoid.coe_add, map_add]
          have hu0 : 0 ≤ l j u.1 := (hS u.1).mp u.2 j
          have hv0 := hr v hv j
          omega }
    have hle : monomialIdeal (K := K) (l := l) (S := S) b ≤ T := by
      apply Ideal.span_le.mpr
      rintro y ⟨x, hx, hxcond, rfl⟩
      intro z hz j
      have hz2 : z ∈ (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : K)).coeff.support := hz
      rw [AddMonoidAlgebra.coeff_single] at hz2
      have hzz : z = ⟨x, hx⟩ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hz2)
      rw [hzz]
      exact hxcond j
    exact fun x hx j => hle hr x hx j
  · intro hr
    have hgen : ∀ x ∈ r.coeff.support,
        AddMonoidAlgebra.single x (1 : K) ∈ monomialIdeal (K := K) (l := l) (S := S) b :=
      fun x hx => Ideal.subset_span ⟨x.1, x.2, hr x hx, rfl⟩
    have hsingle : ∀ x (c : K), AddMonoidAlgebra.single x c =
        AddMonoidAlgebra.single (0 : S) c * AddMonoidAlgebra.single x (1 : K) := by
      intro x c
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    have hrw : r = r.coeff.sum (fun x c => AddMonoidAlgebra.single x c) :=
      (AddMonoidAlgebra.sum_coeff_single r).symm
    rw [hrw]
    simp only [Finsupp.sum]
    apply sum_mem
    intro x hx
    rw [hsingle x (r.coeff x)]
    exact Ideal.mul_mem_left _ _ (hgen x hx)

omit [Fintype J] in
/-- Contraction of a power of the facet prime ideal along the inclusion of `S`
in one facet is detected by that facet's bound alone. -/
theorem mem_comap_mapDomainRingHom_span_facetPi_pow_iff {j : J} {xx : Fin n → ℤ}
    (hxx : l j xx = 1) {b : ℕ} {r : AddMonoidAlgebra K S} :
    r ∈ Ideal.comap
        (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
        (Ideal.span {(facetPi (K := K) (l := l) j hxx) ^ b}) ↔
      ∀ x ∈ r.coeff.support, (b : ℤ) ≤ l j x.1 := by
  classical
  have hinj : Function.Injective
      (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)) := by
    intro a b hab
    exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  have hsupp : (AddMonoidAlgebra.mapDomainRingHom K
        (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)) r).coeff.support =
      Finset.image (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))
        r.coeff.support := by
    simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_support_of_injective hinj]
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, facetPi_pow_dvd_iff (l := l) hxx,
    hsupp]
  constructor
  · intro hr x hx
    have hmem : AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j) x ∈
        Finset.image (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j))
          r.coeff.support :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have h2 := hr _ hmem
    simpa using h2
  · intro hr y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have h2 := hr x hx
    simpa using h2

omit [Fintype J] in
/-- A monomial ideal is the intersection of the contractions of the powers of the
facet prime ideals in the facet localizations. -/
theorem monomialIdeal_eq_iInf_comap {b : J → ℕ} {xx : J → Fin n → ℤ}
    (hxx : ∀ j, l j (xx j) = 1) :
    monomialIdeal (K := K) (l := l) (S := S) b =
      ⨅ j, Ideal.comap
        (AddMonoidAlgebra.mapDomainRingHom K
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := l) hS j)))
        (Ideal.span {(facetPi (K := K) (l := l) j (hxx j)) ^ (b j)}) := by
  classical
  ext r
  rw [mem_monomialIdeal_iff (l := l) hS, Ideal.mem_iInf]
  constructor
  · intro hr j
    rw [mem_comap_mapDomainRingHom_span_facetPi_pow_iff (l := l) hS (hxx j)]
    exact fun x hx => hr x hx j
  · intro hr x hx j
    exact (mem_comap_mapDomainRingHom_span_facetPi_pow_iff (l := l) hS (hxx j)).mp
      (hr j) x hx

end HodgeAtoms
