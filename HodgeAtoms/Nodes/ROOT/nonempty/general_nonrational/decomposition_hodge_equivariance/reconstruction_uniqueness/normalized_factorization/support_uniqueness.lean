module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.unique_normalized_factorization.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul
public noncomputable section

open TauCeti

namespace HodgeAtoms

local notation "𝒮(" p "," e ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- Comparison step of a pos/neg-normalized Birkhoff factorization: `Ring.inverse A * N = 1`.
The parent cancels `A` itself to recover the factors. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness"]
theorem iritaniNormalizedFactorization_comparison
    {K D : Type*} [Fintype K] [DecidableEq K] [LinearOrder K]
    [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (G N Ppos A B : Matrix K K (𝒮(p, e)))
    (hGN : G = N * Ppos) (hGAB : G = A * B)
    (hUnitA : IsUnit A) (hUnitP : IsUnit Ppos)
    (hNegA : ∀ i j d m k (z : ℤ), 0 < z →
      (((((A i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hNegAinv : ∀ i j d m k (z : ℤ), 0 < z →
      (((((Ring.inverse A i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hNegN : ∀ i j d m k (z : ℤ), 0 < z →
      (((((N i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hPosB : ∀ i j d m k (z : ℤ), z < 0 →
      (((((B i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hPosPinv : ∀ i j d m k (z : ℤ), z < 0 →
      (((((Ring.inverse Ppos i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hNormA : ∀ i j d m k,
      (((((A i j).coeff d).coeff m).coeff k).coeff 0) =
        (((((1 : Matrix K K (𝒮(p, e))) i j).coeff d).coeff m).coeff k).coeff 0)
    (hNormN : ∀ i j d m k,
      (((((N i j).coeff d).coeff m).coeff k).coeff 0) =
        (((((1 : Matrix K K (𝒮(p, e))) i j).coeff d).coeff m).coeff k).coeff 0) :
    Ring.inverse A * N = 1 := by
  classical
  let _ : DecidableEq D := Classical.decEq D
  have hAinv : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hUnitA
  have hPmul : Ppos * Ring.inverse Ppos = 1 := Ring.mul_inverse_cancel Ppos hUnitP
  have hCmp : Ring.inverse A * N = B * Ring.inverse Ppos := by
    have hL : Ring.inverse A * G * Ring.inverse Ppos = Ring.inverse A * N := by
      rw [hGN]
      calc
        Ring.inverse A * (N * Ppos) * Ring.inverse Ppos
            = ((Ring.inverse A * N) * Ppos) * Ring.inverse Ppos := by rw [← mul_assoc]
        _ = (Ring.inverse A * N) * (Ppos * Ring.inverse Ppos) := by rw [mul_assoc]
        _ = (Ring.inverse A * N) * 1 := by rw [hPmul]
        _ = Ring.inverse A * N := by rw [mul_one]
    have hR : Ring.inverse A * G * Ring.inverse Ppos = B * Ring.inverse Ppos := by
      rw [hGAB]
      calc
        Ring.inverse A * (A * B) * Ring.inverse Ppos
            = ((Ring.inverse A * A) * B) * Ring.inverse Ppos := by rw [← mul_assoc]
        _ = (1 * B) * Ring.inverse Ppos := by rw [hAinv]
        _ = B * Ring.inverse Ppos := by rw [one_mul]
    exact hL.symm.trans hR
  -- Both supports on the comparison: products preserve nonpositive and nonnegative support.
  have hNegCmp : ∀ i j d m k (z : ℤ), 0 < z →
      ((((((Ring.inverse A * N) i j).coeff d).coeff m).coeff k).coeff z) = 0 := by
    intro i j d m k z hz
    exact loopSupport_matrix_mul p e (P := fun z => z ≤ 0) (Q := fun z => z ≤ 0) (R := fun z => z ≤ 0)
      (fun _ _ ha hb => add_nonpos ha hb) (Ring.inverse A) N
      (fun i j d m k z hz => hNegAinv i j d m k z (not_le.1 hz))
      (fun i j d m k z hz => hNegN i j d m k z (not_le.1 hz)) i j d m k z (not_le.2 hz)
  have hPosCmp : ∀ i j d m k (z : ℤ), z < 0 →
      ((((((Ring.inverse A * N) i j).coeff d).coeff m).coeff k).coeff z) = 0 := by
    intro i j d m k z hz
    rw [hCmp]
    exact loopSupport_matrix_mul p e (P := fun z => 0 ≤ z) (Q := fun z => 0 ≤ z) (R := fun z => 0 ≤ z)
      (fun _ _ ha hb => add_nonneg ha hb) B (Ring.inverse Ppos)
      (fun i j d m k z hz => hPosB i j d m k z (not_le.1 hz))
      (fun i j d m k z hz => hPosPinv i j d m k z (not_le.1 hz)) i j d m k z (not_le.2 hz)
  have hOv := normalizedFactorization_overlap (V := K) (Γ := K) (M := D) p e
    (Ring.inverse A * N) hPosCmp hNegCmp
  exact hOv.2 <| by
    intro i j d m k
    -- `N - C = (A - 1) * C` for the comparison `C`, and `A - 1` has negative support, so
    -- `C` and `N` have the same `z^0` coefficients.
    have hAC : A * (Ring.inverse A * N) = N := by
      rw [← mul_assoc, Ring.mul_inverse_cancel A hUnitA, one_mul]
    have hsub : (A - 1) * (Ring.inverse A * N) = N - Ring.inverse A * N := by
      rw [sub_mul, one_mul, hAC]
    have hAneg : ∀ i j d m k (z : ℤ), ¬ z < 0 →
        (((((A - 1) i j).coeff d).coeff m).coeff k).coeff z = 0 := by
      intro i j d m k z hz
      rw [Matrix.sub_apply, NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub,
        HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero]
      rcases (not_lt.1 hz).eq_or_lt with h0 | h0
      · rw [← h0]
        exact hNormA i j d m k
      · rw [hNegA i j d m k z h0]
        by_cases hij : i = j <;> by_cases hd : d = 0 <;> by_cases hm : m = 0 <;>
          by_cases hk : k = 0 <;>
          simp [Matrix.one_apply, NovikovSeries.coeff_one, SuperMvPowerSeries.coeff_one,
            HahnSeries.coeff_one, LaurentPolynomial.coeff_one, hij, hd, hm, hk, h0.ne']
    have h0 := loopSupport_matrix_mul p e (P := fun z => z < 0) (Q := fun z => z ≤ 0)
      (R := fun z => z < 0) (fun _ _ ha hb => add_neg_of_neg_of_nonpos ha hb)
      (A - 1) (Ring.inverse A * N) hAneg
      (fun i j d m k z hz => hNegCmp i j d m k z (not_le.1 hz)) i j d m k 0 (lt_irrefl 0)
    rw [hsub, Matrix.sub_apply, NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub,
      HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at h0
    exact h0.symm.trans (hNormN i j d m k)

end HodgeAtoms
