module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.OrderOfVanishing

public noncomputable section

open scoped WithZero

namespace HodgeAtoms.Stack

universe u

/-- Ramification scaling for a local homomorphism of discrete valuation rings: if a
uniformizer of the source is not sent to zero, the induced map on fraction fields
multiplies every order of vanishing by the nonzero ramification index `e`, the order of
the image of the uniformizer. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_dvr_scaling"]
theorem dvrOrdFrac_scaling_of_localHom {A B : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Ring.KrullDimLE 1 A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Ring.KrullDimLE 1 B]
    (φ : A →+* B) [IsLocalHom φ] {ϖ : A} (hϖ : Irreducible ϖ) (hφϖ : φ ϖ ≠ 0) :
    ∃ (F : FractionRing A →+* FractionRing B) (e : ℕ), e ≠ 0 ∧
      (∀ z : A, F (algebraMap A (FractionRing A) z) = algebraMap B (FractionRing B) (φ z)) ∧
      ∀ y : FractionRing A, Ring.ordFrac B (F y) = (Ring.ordFrac A y) ^ e := by
  -- φ is injective: its kernel is prime, hence not the maximal ideal
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hker hϖ
    have hprime := RingHom.ker_isPrime φ
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at hn
      have h1 : (1 : A) ∈ RingHom.ker φ := by
        rw [hn]
        exact Ideal.mem_span_singleton_self 1
      simp only [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have hmem : ϖ ^ n ∈ RingHom.ker φ := by
      rw [hn]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hϖmem : ϖ ∈ RingHom.ker φ := (hprime.pow_mem_iff_mem n (Nat.pos_of_ne_zero hn0)).mp hmem
    simp only [RingHom.mem_ker] at hϖmem
    exact hφϖ hϖmem
  -- the fraction field extension
  let g : A →+* FractionRing B := (algebraMap B (FractionRing B)).comp φ
  have hg : ∀ y : nonZeroDivisors A, IsUnit (g y) := by
    intro y
    rw [isUnit_iff_ne_zero]
    have hy : (y : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hφy : φ (y : A) ≠ 0 := fun h => hy (hinj (by rw [h, map_zero]))
    exact fun h => hφy ((IsFractionRing.injective B (FractionRing B)) (by simpa [g] using h))
  letI : Algebra A (FractionRing B) := g.toAlgebra
  let F : FractionRing A →+* FractionRing B := IsLocalization.lift hg
  have hFext : ∀ z : A, F (algebraMap A (FractionRing A) z) =
      algebraMap B (FractionRing B) (φ z) := by
    intro z
    simpa [F, g] using IsLocalization.lift_eq hg z
  -- the ramification index
  have hϖnz : ϖ ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr hϖ.ne_zero
  have hφϖnz : φ ϖ ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_ne_zero.mpr hφϖ
  obtain ⟨e, hec⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (Ring.ord_lt_top hφϖnz))
  have he : Ring.ord B (φ ϖ) = (e : ℕ∞) := hec.symm
  have hnonunit : ¬ IsUnit (φ ϖ) := by
    rw [isUnit_map_iff]
    exact hϖ.not_isUnit
  have he0 : e ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at he
    exact hnonunit ((TauCeti.Ring.ord_eq_zero_iff (φ ϖ)).mp he)
  refine ⟨F, e, he0, hFext, fun y => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    simp [he0]
  · obtain ⟨n, u, hy⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hy0
    have hordAϖ : Ring.ordFrac A (algebraMap A (FractionRing A) ϖ) =
        (((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)) :
          WithZero (Multiplicative ℤ)) := by
      rw [Ring.ordFrac_eq_ord,
        Ring.ordMonoidWithZeroHom_eq_coe (R := A) hϖnz (Ring.ord_of_irreducible hϖ)]
      simp
    have hordBφϖ : Ring.ordFrac B (algebraMap B (FractionRing B) (φ ϖ)) =
        (((Multiplicative.ofAdd (e : ℤ) : Multiplicative ℤ)) :
          WithZero (Multiplicative ℤ)) := by
      rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe (R := B) hφϖnz he]
    have hordAu : Ring.ordFrac A (algebraMap A (FractionRing A) (u : A)) = 1 := by
      rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe (R := A)
        (mem_nonZeroDivisors_iff_ne_zero.mpr u.ne_zero) (Ring.ord_of_isUnit u.isUnit)]
      simp
    have hordBφu : Ring.ordFrac B (algebraMap B (FractionRing B) (φ (u : A))) = 1 := by
      rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe (R := B)
        (mem_nonZeroDivisors_iff_ne_zero.mpr (u.isUnit.map φ).ne_zero)
        (Ring.ord_of_isUnit (u.isUnit.map φ))]
      simp
    have hy' : y = algebraMap A (FractionRing A) (u : A) *
        (algebraMap A (FractionRing A) ϖ) ^ n := by
      rw [hy]
      simp [Units.smul_def, Algebra.smul_def]
    have hFy : F y = algebraMap B (FractionRing B) (φ (u : A)) *
        (algebraMap B (FractionRing B) (φ ϖ)) ^ n := by
      rw [hy', map_mul, map_zpow₀, hFext, hFext]
    rw [hFy, hy']
    simp only [map_mul, map_zpow₀, hordAu, hordBφu, hordAϖ, hordBφϖ, one_mul]
    have hcoe : (((Multiplicative.ofAdd (e : ℤ) : Multiplicative ℤ)) :
        WithZero (Multiplicative ℤ)) =
        ((((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)) :
          WithZero (Multiplicative ℤ))) ^ e := by
      rw [← WithZero.coe_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
    rw [hcoe, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

end HodgeAtoms.Stack
