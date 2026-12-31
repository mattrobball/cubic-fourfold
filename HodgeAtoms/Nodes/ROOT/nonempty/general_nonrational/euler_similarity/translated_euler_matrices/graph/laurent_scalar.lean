module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.laurent_z_zero_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.scaled_entries

public section

open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The ring homomorphism `φ : L →+* LaurentSeries ℂ` supplied by `laurentZZeroEval` fixes the
complex scalars. -/
theorem laurentZZeroEval_algebraMap (r : ℤ) (m₀ : ℕ) (hm : 0 < m₀) :
    letI := (blowupLaurent ℂ r).2.1
    letI := (blowupLaurent ℂ r).2.2.1
    let lc : ℤ → (blowupLaurent ℂ r).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ r).2.2.2.2.1.2.2 0 k
    ∃ φ : (blowupLaurent ℂ r).1 →+* LaurentSeries ℂ,
      (∀ y (n : ℤ), (φ y).coeff n =
        if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0) ∧
      (∀ v, φ (algebraMap ℂ (blowupLaurent ℂ r).1 v) =
        algebraMap ℂ (LaurentSeries ℂ) v) := by
  classical
  obtain ⟨φ, hφ⟩ := (laurentZZeroEval r m₀ hm).2.2
  refine ⟨φ, hφ, fun v => ?_⟩
  ext k
  rw [hφ]
  change (if (m₀ : ℤ) ∣ k then
      (blowupLaurent ℂ r).presentation.coefficient 0 (k / m₀)
        (algebraMap ℂ (blowupLaurent ℂ r).carrier v) else 0) =
    (algebraMap ℂ (LaurentSeries ℂ) v).coeff k
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  rw [blowupCoefficient_algebraMap r v 0 (k / m₀)]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hdiv : (m₀ : ℤ) ∣ k
    · have hne : k / (m₀ : ℤ) ≠ 0 := by
        intro hzero
        apply hk0
        calc k = (m₀ : ℤ) * (k / (m₀ : ℤ)) := (Int.mul_ediv_cancel' hdiv).symm
          _ = (m₀ : ℤ) * 0 := by rw [hzero]
          _ = 0 := mul_zero _
      rw [ite_eq_left hdiv]
      simp [hne, hk0]
    · rw [ite_eq_right hdiv]
      simp [hk0]

end HodgeAtoms
