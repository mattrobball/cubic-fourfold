module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Complex.Basic
import TauCeti.RingTheory.LaurentSeries.Multiplication
import Mathlib.Tactic

public section
namespace HodgeAtoms

/-- Convolution against a power series starting from any specified lower
bound for the right factor. The coefficients need not commute. -/
theorem coeff_ofPowerSeries_mul_shift {A : Type*} [Ring A]
    (P : PowerSeries A) (f : LaurentSeries A) (o : ℤ) (hf : ∀ k < o, f.coeff k = 0)
    (L : ℕ) :
    (HahnSeries.ofPowerSeries ℤ A P * f).coeff ((L : ℤ) + o) =
      ∑ e ∈ Finset.range (L+1), PowerSeries.coeff e P * f.coeff (((L-e : ℕ) : ℤ) + o) := by
  have hP : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ A P).orderTop := by
    refine HahnSeries.le_orderTop_iff_forall.mpr fun i hi => ?_
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    intro h
    obtain ⟨n,_,rfl⟩ := h
    exact (not_lt.mpr (Int.natCast_nonneg n)) (WithTop.coe_lt_coe.mp hi)
  have h : (o : WithTop ℤ) ≤ f.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun k hk => hf k (WithTop.coe_lt_coe.mp hk)
  rw [LaurentSeries.coeff_mul_eq_sum hP h]
  symm
  refine Finset.sum_bij (fun e _ => (e : ℤ)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ he
    exact_mod_cast he
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    exact ⟨i.toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    have := Finset.mem_range.mp hi
    rw [show ((L-i : ℕ) : ℤ) + o = (L : ℤ) + o - i by omega]

/-- After a change of scalars, the exponential of a series without
constant term acts on a Laurent input by a finite Taylor sum in each degree. -/
theorem coeff_map_exp_mul {R A : Type*} [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    [IsScalarTower ℚ ℂ R] [Ring A] [Algebra ℂ A] (ι : R →ₐ[ℂ] A)
    (P : PowerSeries R) (hP : PowerSeries.constantCoeff P = 0)
    (f : LaurentSeries A) (o : ℤ) (hf : ∀ k < o, f.coeff k = 0) (L : ℕ) :
    (HahnSeries.ofPowerSeries ℤ A (PowerSeries.map ι.toRingHom
      (PowerSeries.subst P (PowerSeries.exp R))) * f).coeff ((L : ℤ) + o) =
    ∑ r ∈ Finset.range (L+1), (r.factorial : ℂ)⁻¹ •
      (HahnSeries.ofPowerSeries ℤ A (PowerSeries.map ι.toRingHom (P ^ r)) * f).coeff
        ((L : ℤ) + o) := by
  have hc (e : ℕ) (he : e ∈ Finset.range (L+1)) :
      PowerSeries.coeff e (PowerSeries.subst P (PowerSeries.exp R)) =
        ∑ r ∈ Finset.range (L+1), (r.factorial : ℂ)⁻¹ • PowerSeries.coeff e (P ^ r) := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hP)]
    have hs : Function.support (fun r : ℕ => PowerSeries.coeff r (PowerSeries.exp R) •
        PowerSeries.coeff e (P ^ r)) ⊆ ↑(Finset.range (L+1)) := by
      intro r hr
      by_contra hn
      have hne : e < r := by simp only [Finset.mem_range, Finset.mem_coe] at he hn; omega
      have hz := PowerSeries.le_order_iff.mp
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r hP) e (by exact_mod_cast hne)
      exact hr (by simp [hz])
    rw [finsum_eq_sum_of_support_subset _ hs]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [PowerSeries.coeff_exp, smul_eq_mul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℚ ℂ R]
    simp
  simp only [coeff_ofPowerSeries_mul_shift _ f o hf, PowerSeries.coeff_map, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.range (L+1)) (t := Finset.range (L+1))]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hc e he, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_smul, smul_mul_assoc]

end HodgeAtoms
