module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

public noncomputable section

open scoped WithZero

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Pure algebra step: if a uniformizer of a discrete valuation ring `A` is algebraic
over a field `F` mapping into the fraction field of `A`, then some unit of `F` has
nonzero order in `A`. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_nonzero_order_dvr_algebraic"]
theorem exists_unit_ordFrac_ne_one_of_eval₂_eq_zero_irreducible
    {F : Type u} [CommRing F] [Nontrivial F] {A : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    {L : Type u} [Field L] [Algebra A L] [IsFractionRing A L]
    (σ : F →+* L) (ϖ : A) (hϖ : Irreducible ϖ)
    (hF : ∀ a : F, a ≠ 0 → IsUnit a)
    (halg : ∃ q : Polynomial F, q ≠ 0 ∧
      Polynomial.eval₂ σ (algebraMap A L ϖ) q = 0) :
    ∃ u : Fˣ, Ring.ordFrac A (σ u) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  classical
  set π : L := algebraMap A L ϖ with hπdef
  have hπ : π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).2 hϖ.ne_zero
  obtain ⟨q0, hq0, heval0⟩ := halg
  have hex : ∃ n : ℕ, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree = n ∧
      Polynomial.eval₂ σ π q = 0 :=
    ⟨q0.natDegree, q0, hq0, rfl, heval0⟩
  obtain ⟨q, hqne, hqdeg, heval⟩ := Nat.find_spec hex
  have hc0 : q.coeff 0 ≠ 0 := by
    by_contra hc
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc
    have hrne : r ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hr
      exact hqne hr
    have hevalr : Polynomial.eval₂ σ π r = 0 := by
      have hmul : π * Polynomial.eval₂ σ π r = 0 := by
        rw [← heval, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X]
      exact (mul_eq_zero.mp hmul).resolve_left hπ
    have hdeglt : r.natDegree < q.natDegree := by
      rw [hr, Polynomial.natDegree_X_mul hrne]
      exact Nat.lt_succ_self _
    have hle := Nat.find_min' hex ⟨r, hrne, rfl, hevalr⟩
    rw [← hqdeg] at hle
    exact absurd hle (not_le_of_gt hdeglt)
  have hunit : ∀ a : F, ∃ b : A, algebraMap A L b = σ a ∧ (a ≠ 0 → IsUnit b) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha], fun h => absurd ha h⟩
    obtain ⟨ua, rfl⟩ := hF a ha
    have hord : Ring.ordFrac A (σ (ua : F)) = 1 := hcon ua
    have hord' : Ring.ordFrac A (σ (ua : F)) = Ring.ordFrac A (1 : L) := by
      rw [hord, map_one]
    obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq (σ (ua : F)) 1 hord'
    have hu1 : algebraMap A L (u : A) * σ (ua : F) = 1 := by
      rw [Units.smul_def, Algebra.smul_def] at hu
      exact hu
    have hua_ne : algebraMap A L (u : A) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A L)).2 u.ne_zero
    refine ⟨((u⁻¹ : Aˣ) : A), ?_, fun _ => ⟨u⁻¹, rfl⟩⟩
    have hmul : algebraMap A L (u : A) * algebraMap A L ((u⁻¹ : Aˣ) : A) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel]
      simp
    exact mul_left_cancel₀ hua_ne (hmul.trans hu1.symm)
  choose b hb hbu using hunit
  have hsum : algebraMap A L (b (q.coeff 0)) +
      π * algebraMap A L (∑ i ∈ Finset.range q.natDegree,
        b (q.coeff (i + 1)) * ϖ ^ i) = 0 := by
    have h1 : (∑ i ∈ Finset.range (q.natDegree + 1),
        algebraMap A L (b (q.coeff i)) * π ^ i) = 0 := by
      rw [← heval, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb]
    rw [Finset.sum_range_succ'] at h1
    simp only [pow_zero, mul_one] at h1
    have h2 : algebraMap A L (b (q.coeff 0)) +
        (∑ i ∈ Finset.range q.natDegree,
          algebraMap A L (b (q.coeff (i + 1))) * π ^ (i + 1)) = 0 := by
      rw [add_comm]
      exact h1
    have hterm : ∀ i : ℕ, π * algebraMap A L (b (q.coeff (i + 1)) * ϖ ^ i) =
        algebraMap A L (b (q.coeff (i + 1))) * π ^ (i + 1) := by
      intro i
      rw [map_mul, map_pow, ← hπdef, pow_succ]
      ring
    rw [map_sum, Finset.mul_sum, ← h2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hA : b (q.coeff 0) +
      ϖ * (∑ i ∈ Finset.range q.natDegree, b (q.coeff (i + 1)) * ϖ ^ i) = 0 := by
    have key : algebraMap A L (b (q.coeff 0) +
        ϖ * (∑ i ∈ Finset.range q.natDegree, b (q.coeff (i + 1)) * ϖ ^ i)) = 0 := by
      simp only [map_add, map_mul, ← hπdef]
      exact hsum
    exact (IsFractionRing.injective A L) (key.trans (map_zero _).symm)
  have hϖmem : ϖ ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.mem_maximalIdeal ϖ).2 (mem_nonunits_iff.2 hϖ.not_isUnit)
  have hmem : b (q.coeff 0) ∈ IsLocalRing.maximalIdeal A := by
    have h2 : ϖ * (∑ i ∈ Finset.range q.natDegree, b (q.coeff (i + 1)) * ϖ ^ i) ∈
        IsLocalRing.maximalIdeal A :=
      Ideal.mul_mem_right _ _ hϖmem
    have h3 : b (q.coeff 0) =
        -(ϖ * (∑ i ∈ Finset.range q.natDegree, b (q.coeff (i + 1)) * ϖ ^ i)) :=
      eq_neg_of_add_eq_zero_left hA
    rw [h3]
    exact neg_mem h2
  exact (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).mp hmem)) (hbu _ hc0)

end HodgeAtoms.Stack.IntegralSubstack
