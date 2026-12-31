module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Order

public noncomputable section

namespace HodgeAtoms

open PowerSeries

/-- The finite coefficient logarithm separates an exponential factor when
both series have central coefficients, even in a noncommutative algebra. -/
theorem baseOrigin_log_mul_exp {A : Type} [Ring A] [Algebra ℂ A]
    (U V : PowerSeries A) (hu : constantCoeff U = 0) (hv : constantCoeff V = 1)
    (hU : ∀ i, coeff i U ∈ Subalgebra.center ℂ A)
    (hV : ∀ i, coeff i V ∈ Subalgebra.center ℂ A) :
    let e : PowerSeries A := PowerSeries.mk fun k => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • coeff k (U ^ i)
    let l (W : PowerSeries A) := PowerSeries.mk fun k =>
      ∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / ((i : ℂ) + 1)) • coeff k ((W - 1) ^ (i + 1))
    l (e * V) = U + l V := by
  intro e l
  let B := ↥(Subalgebra.center ℂ A)
  letI : Algebra ℚ B := ((algebraMap ℂ B).comp (algebraMap ℚ ℂ)).toAlgebra
  let φ : B →ₐ[ℂ] A := (Subalgebra.center ℂ A).val
  let F := PowerSeries.map φ.toRingHom
  let u : PowerSeries B := PowerSeries.mk fun i => ⟨coeff i U, hU i⟩
  let v : PowerSeries B := PowerSeries.mk fun i => ⟨coeff i V, hV i⟩
  have hfu : F u = U := by
    apply PowerSeries.ext
    intro k
    rw [show F = PowerSeries.map φ.toRingHom from rfl, coeff_map]
    unfold u
    rw [coeff_mk]
    rfl
  have hfv : F v = V := by
    apply PowerSeries.ext
    intro k
    unfold F v
    rw [coeff_map, coeff_mk]
    rfl
  have hu' : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold u
    rw [coeff_mk]
    exact Subtype.ext ((coeff_zero_eq_constantCoeff_apply U).trans hu)
  have hv' : constantCoeff v = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    unfold v
    rw [coeff_mk]
    exact Subtype.ext ((coeff_zero_eq_constantCoeff_apply V).trans hv)
  have heval (W : PowerSeries B) (hw : constantCoeff W = 0) (p : PowerSeries ℂ) (k : ℕ) :
      coeff k (F ((PowerSeries.map (algebraMap ℂ B) p).subst W)) =
        ∑ i ∈ Finset.range (k + 1), coeff i p • coeff k (F W ^ i) := by
    unfold F
    rw [coeff_map, coeff_subst' (HasSubst.of_constantCoeff_zero' hw),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)), map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_pow, coeff_map, coeff_map, smul_eq_mul, ← Algebra.smul_def]
      exact φ.map_smul' _ _
    · intro i hi
      apply Finset.mem_range.mpr
      by_contra! h
      apply hi
      dsimp only
      rw [coeff_pow_eq_zero_of_lt hw (show k < i by omega), smul_zero]
  have he : F ((exp B).subst u) = e := by
    apply PowerSeries.ext
    intro k
    unfold e
    rw [coeff_mk, ← map_exp (algebraMap ℂ B), heval u hu', hfu]
    simp [coeff_exp]
  have hl (W : PowerSeries B) (hw : constantCoeff W = 1) : F (logOf W) = l (F W) := by
    apply PowerSeries.ext
    intro k
    unfold l
    rw [coeff_mk, logOf_eq, ← map_log (algebraMap ℂ B)]
    refine (heval (W - 1) (by rw [map_sub, hw, map_one, sub_self]) (log ℂ) k).trans ?_
    rw [map_sub, map_one, Finset.sum_range_succ']
    simp only [coeff_log_eq_neg_one_pow_div, Nat.cast_zero, div_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ (-1 : ℂ) (i + 1), pow_succ (-1 : ℂ) i, Nat.cast_add, Nat.cast_one]
    simp
  have h0 : constantCoeff ((exp B).subst u) = 1 := constantCoeff_subst_exp hu'
  have hprod : constantCoeff ((exp B).subst u * v) = 1 := by
    rw [map_mul]
    exact (congrArg₂ (· * ·) h0 hv').trans (one_mul 1)
  calc
    l (e * V) = l (F ((exp B).subst u * v)) := by rw [map_mul, he, hfv]
    _ = F (logOf ((exp B).subst u * v)) := (hl _ hprod).symm
    _ = F (logOf ((exp B).subst u) + logOf v) :=
      congrArg (fun W : PowerSeries B => F W) (logOf_mul h0 hv')
    _ = F (u + logOf v) :=
      congrArg (fun W : PowerSeries B => F (W + logOf v)) (logOf_subst_exp hu')
    _ = F u + F (logOf v) := map_add F u (logOf v)
    _ = U + l (F v) := by rw [hfu, hl v hv']
    _ = U + l V := by rw [hfv]

end HodgeAtoms
