module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_shift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- Product over all roots of the one-root normal-factor shift at the center
weights: the normal factor at the moved roots `-z`, `ε i + z` times
`∏ i, (1 - (ε i + z) u)` is the normal factor at the roots `0`, `ε i`. -/
theorem weightedStationaryNormalFactor_optionShift {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : ℕ) (z : Rˣ) (ε : Fin r → R) :
    weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim (-(z : R)) (fun i => ε i + (z : R))) z *
      (∏ i, (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X)) =
    weightedStationaryNormalFactor (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 ε) z := by
  classical
  have hfact : ∀ (W : Option (Fin r) → ℚˣ) (Roots : Option (Fin r) → R),
      weightedStationaryNormalFactor W Roots z =
        ∏ i, weightedStationaryNormalFactor (fun _ : Unit => W i) (fun _ => Roots i) z := by
    intro W Roots
    rw [weightedStationaryNormalFactor_eq]
    apply Finset.prod_congr rfl
    intro i _
    rw [weightedStationaryNormalFactor_unit_eq]
  have hnone : weightedStationaryNormalFactor (fun _ : Unit => (1 : ℚˣ))
        (fun _ => (-(z : R))) z =
      weightedStationaryNormalFactor (fun _ : Unit => (1 : ℚˣ)) (fun _ => (0 : R)) z := by
    have h := weightedStationaryNormalFactor_rootShift (R := R) (1 : ℚˣ) 0 z
    simp only [Units.val_one, map_one, map_zero, zero_mul, add_zero, zero_sub, mul_one,
      one_mul] at h
    exact h.symm
  have hsome : ∀ i : Fin r,
      weightedStationaryNormalFactor (fun _ : Unit => (-1 : ℚˣ))
          (fun _ => (ε i + (z : R))) z *
        (1 - PowerSeries.C (ε i + (z : R)) * PowerSeries.X) =
      weightedStationaryNormalFactor (fun _ : Unit => (-1 : ℚˣ)) (fun _ => ε i) z := by
    intro i
    have h := weightedStationaryNormalFactor_rootShift (R := R) (-1 : ℚˣ) (ε i + (z : R)) z
    simp only [add_sub_cancel_right, Units.val_neg, Units.val_one, map_neg, map_one] at h
    linear_combination -h
  rw [hfact, hfact, Fintype.prod_option, Fintype.prod_option, mul_assoc,
    ← Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) hnone (Finset.prod_congr rfl fun i _ => hsome i)

end HodgeAtoms
