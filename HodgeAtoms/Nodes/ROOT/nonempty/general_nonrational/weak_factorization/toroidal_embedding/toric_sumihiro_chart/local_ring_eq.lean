module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.weight_support
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A normal local ring of a toric variety is a localization of a monomial algebra

Let `K` be the function field of a torus with coordinate ring `ℂ[G]` and let `O` be a local
subring of `K` which is an intersection of subrings `L`, each of which is either a localization of
`ℂ[G]` at a prime ideal or a subring on which every translate of an element divided by the element
lies in `L`. Then every element of `O` is a quotient `a / h` of elements of `ℂ[G]` all of whose
monomials lie in `O`, with `h` a unit of `O`.
-/

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] [Algebra ℂ K] {G : Type*} [CommGroup G]

/-- The subspace of the elements `r` of a group algebra with `ι r / b` in a subalgebra. -/
private def quotientSubspace (ι : MonoidAlgebra ℂ G →ₐ[ℂ] K) (L : Subalgebra ℂ K) (b : K) :
    Submodule ℂ (MonoidAlgebra ℂ G) where
  carrier := {r | ι r * b⁻¹ ∈ L}
  add_mem' := fun {x y} hx hy => by
    show ι (x + y) * b⁻¹ ∈ L
    rw [map_add, add_mul]
    exact L.add_mem hx hy
  zero_mem' := by
    show ι 0 * b⁻¹ ∈ L
    rw [map_zero, zero_mul]
    exact L.zero_mem
  smul_mem' := fun c x hx => by
    show ι (c • x) * b⁻¹ ∈ L
    rw [map_smul, smul_mul_assoc]
    exact L.smul_mem hx c

/-- If a subring contains the quotients of the translates of an element `g` by `b`, then it contains
the quotients of the monomials of `g` by `b`. -/
private theorem single_mul_inv_mem (hG : ∀ m m' : G, (∀ t : G →* ℂˣ, t m = t m') → m = m')
    (ι : MonoidAlgebra ℂ G →ₐ[ℂ] K) (L : Subalgebra ℂ K) (b : K) {g : MonoidAlgebra ℂ G}
    (hg : ∀ t : G →* ℂˣ, ι (torusTwist t g) * b⁻¹ ∈ L) {m : G} (hm : g.coeff m ≠ 0) :
    ι (MonoidAlgebra.single m 1) * b⁻¹ ∈ L :=
  single_mem_of_forall_torusTwist_mem hG (quotientSubspace ι L b) hg hm

/-- If a quotient of coprime elements of a factorial ring lies in the localization at a prime ideal,
then the denominator does not lie in this prime ideal. -/
private theorem notMem_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ι : R →+* K} (hι : Function.Injective ι) {a b : R} (hb : b ≠ 0)
    (hab : IsRelPrime a b) (Q : Ideal R) [Q.IsPrime]
    (h : ∃ s ∉ Q, ∃ c, ι a * (ι b)⁻¹ * ι s = ι c) : b ∉ Q := by
  intro hbQ
  obtain ⟨s, hs, c, hc⟩ := h
  have hb' : ι b ≠ 0 := (map_ne_zero_iff ι hι).2 hb
  have h1 : a * s = c * b := hι (by
    rw [map_mul, map_mul, ← hc]
    field_simp)
  have h2 : b ∣ s := hab.symm.dvd_of_dvd_mul_left (Dvd.intro_left c h1.symm)
  exact hs (Q.mem_of_dvd h2 hbQ)

/-- Let `O` be a local ring in the fraction field `K` of a factorial group algebra `ℂ[G]` which is
the intersection of a family of subalgebras `L`. Suppose that each `L` contains `ℂ[G]` and is its
localization at a prime ideal, or contains the quotient of every translate of a nonzero element of
`ℂ[G]` by this element. Then every element of `O` is a quotient of two elements of `ℂ[G]` whose
monomials lie in `O` and the denominator is a unit of `O`. -/
theorem exists_eq_div_of_mem_iInf [IsDomain (MonoidAlgebra ℂ G)]
    [UniqueFactorizationMonoid (MonoidAlgebra ℂ G)]
    (hG : ∀ m m' : G, (∀ t : G →* ℂˣ, t m = t m') → m = m')
    (ι : MonoidAlgebra ℂ G →ₐ[ℂ] K) (hι : Function.Injective ι)
    (hfrac : ∀ z : K, ∃ a b, b ≠ 0 ∧ z = ι a * (ι b)⁻¹)
    {J : Type*} (L : J → Subalgebra ℂ K)
    (hL : ∀ j, ((∀ r, ι r ∈ L j) ∧ ∃ Q : Ideal (MonoidAlgebra ℂ G), Q.IsPrime ∧
        (∀ s ∉ Q, (ι s)⁻¹ ∈ L j) ∧ ∀ z ∈ L j, ∃ s ∉ Q, ∃ c, z * ι s = ι c) ∨
      ∀ b : MonoidAlgebra ℂ G, b ≠ 0 → ∀ t : G →* ℂˣ, ι (torusTwist t b) * (ι b)⁻¹ ∈ L j)
    (O : Subalgebra ℂ K) (hO : ∀ z, z ∈ O ↔ ∀ j, z ∈ L j) [IsLocalRing O] {z : K} (hz : z ∈ O) :
    ∃ a h : MonoidAlgebra ℂ G,
      (∀ m, a.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈ O) ∧
      (∀ m, h.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈ O) ∧
      h ≠ 0 ∧ (ι h)⁻¹ ∈ O ∧ z = ι a * (ι h)⁻¹ := by
  classical
  -- monomials of an element of `ℂ[G]` which lies in `O`
  have hmono : ∀ r : MonoidAlgebra ℂ G, ι r ∈ O →
      ∀ m, r.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) ∈ O := by
    intro r hr m hm
    refine (hO _).2 fun j => ?_
    rcases hL j with ⟨h1, -⟩ | h2
    · exact h1 _
    · have hr0 : r ≠ 0 := fun h => hm (by rw [h]; rfl)
      have h3 := single_mul_inv_mem hG ι (L j) 1 (g := r) (fun t => by
        rw [inv_one, mul_one]
        have h4 := (L j).mul_mem (h2 r hr0 t) ((hO _).1 hr j)
        rwa [inv_mul_cancel_right₀ ((map_ne_zero_iff ι hι).2 hr0)] at h4) hm
      rwa [inv_one, mul_one] at h3
  obtain ⟨a, b, hb, hab, hz'⟩ : ∃ a b, b ≠ 0 ∧ IsRelPrime a b ∧ z = ι a * (ι b)⁻¹ := by
    obtain ⟨a, b, hb, h⟩ := hfrac z
    obtain ⟨a', b', c, h1, h2, h3⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b hb
    have hb' : b' ≠ 0 := right_ne_zero_of_mul (h3 ▸ hb)
    have hc : ι c ≠ 0 := (map_ne_zero_iff ι hι).2 (left_ne_zero_of_mul (h3 ▸ hb))
    have hb'' : ι b' ≠ 0 := (map_ne_zero_iff ι hι).2 hb'
    refine ⟨a', b', hb', h1, ?_⟩
    rw [h, ← h2, ← h3, map_mul, map_mul]
    field_simp
  have hb' : ι b ≠ 0 := (map_ne_zero_iff ι hι).2 hb
  -- the monomials of the denominator divided by the denominator lie in `O`
  have h1 : ∀ m, b.coeff m ≠ 0 → ι (MonoidAlgebra.single m 1) * (ι b)⁻¹ ∈ O := by
    intro m hm
    refine (hO _).2 fun j => ?_
    rcases hL j with ⟨h1, Q, hQ, hQ1, hQ2⟩ | h2
    · refine (L j).mul_mem (h1 _) (hQ1 _ (notMem_of_isRelPrime (ι := ι.toRingHom) hι hb hab Q ?_))
      exact hQ2 _ (hz' ▸ (hO _).1 hz j)
    · exact single_mul_inv_mem hG ι (L j) (ι b) (h2 b hb) hm
  -- one of them is a unit
  obtain ⟨m₀, hm₀, hu⟩ : ∃ m₀, b.coeff m₀ ≠ 0 ∧ (ι (MonoidAlgebra.single m₀ 1) * (ι b)⁻¹)⁻¹ ∈ O := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ m : b.coeff.support, (⟨ι (MonoidAlgebra.single m.1 1) * (ι b)⁻¹,
        h1 m (Finsupp.mem_support_iff.1 m.2)⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      intro m
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      obtain ⟨v, hv⟩ := hunit.exists_right_inv
      refine hcon m (Finsupp.mem_support_iff.1 m.2) ?_
      have h3 := congrArg Subtype.val hv
      have h4 : (ι (MonoidAlgebra.single m.1 1) * (ι b)⁻¹)⁻¹ = v := DivisionMonoid.inv_eq_of_mul _ _ h3
      rw [h4]
      exact v.2
    have h3 : (1 : O) = ∑ m : b.coeff.support, algebraMap ℂ O (b.coeff m) *
        ⟨ι (MonoidAlgebra.single m.1 1) * (ι b)⁻¹, h1 m (Finsupp.mem_support_iff.1 m.2)⟩ := by
      refine Subtype.ext ?_
      refine Eq.trans ?_ (map_sum O.val _ _).symm
      show (1 : K) = ∑ m : b.coeff.support, algebraMap ℂ K (b.coeff m) *
        (ι (MonoidAlgebra.single m.1 1) * (ι b)⁻¹)
      have h4 : ι b = ∑ m : b.coeff.support, algebraMap ℂ K (b.coeff m) *
          ι (MonoidAlgebra.single m.1 1) := by
        conv_lhs => rw [← MonoidAlgebra.sum_coeff_single b]
        rw [Finsupp.sum, map_sum, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Algebra.smul_def, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [← mul_inv_cancel₀ hb']
      nth_rewrite 1 [h4]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
    refine (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [h3]
    exact sum_mem fun m _ => Ideal.mul_mem_left _ _ (h2 m)
  -- divide numerator and denominator by the monomial of `m₀`
  let x := MonoidAlgebra.single (m₀⁻¹) (1 : ℂ)
  have hx : ι x = (ι (MonoidAlgebra.single m₀ 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, map_one]
  have hm₀' : ι (MonoidAlgebra.single m₀ 1) ≠ 0 := fun h => by
    have h5 : (MonoidAlgebra.single m₀ (1 : ℂ)) = 0 := hι (h.trans (map_zero ι).symm)
    have h6 := congrArg (fun r : MonoidAlgebra ℂ G => r.coeff m₀) h5
    simp at h6
  have hh : ι (b * x) ∈ O := by
    rw [map_mul, hx]
    rwa [mul_inv, inv_inv, mul_comm] at hu
  have hhinv : (ι (b * x))⁻¹ ∈ O := by
    rw [map_mul, hx, mul_inv, inv_inv, mul_comm]
    exact h1 m₀ hm₀
  have hzx : z = ι (a * x) * (ι (b * x))⁻¹ := by
    rw [map_mul, map_mul, hx, hz']
    field_simp
  have ha : ι (a * x) ∈ O := by
    have h7 := O.mul_mem hz hh
    rwa [hzx, inv_mul_cancel_right₀ (by
      rw [map_mul, hx]; exact mul_ne_zero hb' (inv_ne_zero hm₀'))] at h7
  refine ⟨a * x, b * x, hmono _ ha, hmono _ hh, ?_, hhinv, hzx⟩
  intro h
  have : ι (b * x) = 0 := by rw [h, map_zero]
  rw [map_mul, hx] at this
  exact (mul_ne_zero hb' (inv_ne_zero hm₀')) this

end HodgeAtoms
