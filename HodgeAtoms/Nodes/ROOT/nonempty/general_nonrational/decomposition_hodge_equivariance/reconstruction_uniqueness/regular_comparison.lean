module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Regularity of the full-cone quotient after substitution. -/
theorem loopComparison_nonneg
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (V : K → 𝒮(p,e,LaurentSeries ℂ))
    (A Φ Ψ : Matrix K K 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) :
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := NovikovSeries.single 0
      (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let pos (B : Matrix K K R) := ∀ i j d m k (z : ℤ), z < 0 →
      ((((B i j).coeff d).coeff m).coeff k).coeff z = 0
    IsUnit A → A.map origin = 1 → pos A → pos Φ →
    (∀ i j, IsLoopBulkSubstitution p e V ((Φ * Ring.inverse A) i j) (Ψ i j)) →
    pos Ψ := by
  intro R origin pos hu h0 ha hφ hsub
  have hinv : pos (Ring.inverse A) := by
    apply loopNonneg_inverse p e hp hfin A hu ha
    · rw [h0]
      exact isUnit_one
    · change pos (Ring.inverse (A.map origin))
      rw [h0, Ring.inverse_one, ← h0]
      intro i j d m k z hz
      change ((((origin (A i j)).coeff d).coeff m).coeff k).coeff z = 0
      unfold origin
      by_cases hd : d = 0
      · subst d
        rw [NovikovSeries.coeff_single_same]
        by_cases hm : m = 0
        · subst m
          rw [SuperMvPowerSeries.coeff_zero_C]
          exact ha i j 0 0 k z hz
        · rw [SuperMvPowerSeries.coeff_C_of_ne_zero hm, HahnSeries.coeff_zero]
          rfl
      · rw [NovikovSeries.coeff_single_of_ne hd]
        rfl
  have hsum : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ a + b := fun _ _ => add_nonneg
  have hprod := loopSupport_matrix_mul p e hsum Φ (Ring.inverse A)
    (fun i j d m k z hz => hφ i j d m k z (lt_of_not_ge hz))
    (fun i j d m k z hz => hinv i j d m k z (lt_of_not_ge hz))
  exact fun i j => loopNonneg_subst p e V _ _ (hsub i j)
    (fun d m k z hz => hprod i j d m k z (not_le.mpr hz))

end HodgeAtoms
