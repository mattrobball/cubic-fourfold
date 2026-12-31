module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- An additive weight on the curve lattice extends to the lattice with the extra Laurent exponent so that
`s` steps of the Laurent exponent have minus the weight of the vector `(0, (0, 1, -1))`. -/
theorem exists_fourierCommonWeight (A : Type) [AddCommGroup A] (s : ℕ) (hs : s ≠ 0)
    (χ : A × (Fin 3 → ℤ) →+ ℂ) :
    ∃ dη : (A × (Fin 3 → ℤ)) × ℤ →+ ℂ, (∀ l, dη (l, 0) = χ l) ∧
      dη (0, (s : ℤ)) = -dη ((0, ![0, 1, -1]), 0) := by
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have h1 : ∀ l, (χ.coprod ((AddMonoidHom.mulRight (-(χ (0, ![0, 1, -1])) / s)).comp
      (Int.castAddHom ℂ))) (l, 0) = χ l := by
    intro l
    rw [AddMonoidHom.coprod_apply, map_zero, add_zero]
  refine ⟨_, h1, ?_⟩
  rw [h1, AddMonoidHom.coprod_apply, map_zero, zero_add]
  change ((s : ℤ) : ℂ) * (-(χ (0, ![0, 1, -1])) / s) = _
  rw [Int.cast_natCast]
  field_simp

/-- A weight for which `s` steps of the Laurent exponent have minus the weight of `(0, (0, 1, -1))` takes
the same value on a vector and on its substituted exponent. -/
theorem fourierCommonWeight_substitution {A : Type} [AddCommGroup A] (s : ℕ)
    (dη : (A × (Fin 3 → ℤ)) × ℤ →+ ℂ) (hη : dη (0, (s : ℤ)) = -dη ((0, ![0, 1, -1]), 0))
    (v : A × (Fin 3 → ℤ)) :
    dη ((blowupSubstitutionCoordinates A s).1 v, (blowupSubstitutionCoordinates A s).2 v) = dη (v, 0) := by
  have h : ((blowupSubstitutionCoordinates A s).1 v, (blowupSubstitutionCoordinates A s).2 v) =
      (v, 0) + v.2 2 • (((0, ![0, 1, -1]), 0) + (0, (s : ℤ)) : (A × (Fin 3 → ℤ)) × ℤ) := by
    rw [(blowupSubstitutionCoordinates_apply A s v).1, (blowupSubstitutionCoordinates_apply A s v).2]
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_
    · simp
    · fin_cases i <;> simp
    · simp [mul_comm]
  rw [h, map_add, map_zsmul, map_add, hη, add_neg_cancel, smul_zero, add_zero]

/-- The weight of a vector with Laurent exponent `k`: the weight of the vector minus `k / s` times the weight
of `(0, (0, 1, -1))`. -/
theorem fourierCommonWeight_apply {A : Type} [AddCommGroup A] (s : ℕ) (hs : s ≠ 0)
    (dη : (A × (Fin 3 → ℤ)) × ℤ →+ ℂ) (hη : dη (0, (s : ℤ)) = -dη ((0, ![0, 1, -1]), 0))
    (l : A × (Fin 3 → ℤ)) (k : ℤ) :
    dη (l, k) = dη (l, 0) - dη ((0, ![0, 1, -1]), 0) * ((k : ℂ) / s) := by
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have h0 : ∀ k : ℤ, dη (0, k) = (k : ℂ) * dη (0, 1) := by
    intro k
    have h : ((0, k) : (A × (Fin 3 → ℤ)) × ℤ) = k • (0, 1) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [h, map_zsmul, zsmul_eq_mul]
  have h1 : ((l, k) : (A × (Fin 3 → ℤ)) × ℤ) = (l, 0) + (0, k) := by
    refine Prod.ext ?_ ?_ <;> simp
  have h2 : (s : ℂ) * dη (0, 1) = -dη ((0, ![0, 1, -1]), 0) := by
    rw [← hη, h0 s, Int.cast_natCast]
  have h3 : dη (0, 1) = -dη ((0, ![0, 1, -1]), 0) / s := by
    rw [← h2, mul_div_cancel_left₀ _ hs']
  rw [h1, map_add, h0 k, h3]
  ring

/-- For the ramification index `s` of the codimension `r`: the Laurent step `s / (r - 1)` has the weight
`-1 / (r - 1)` times the weight of `(0, (0, 1, -1))`, and the exponent `r s / (2 (r - 1))` of the
amplitude has the weight `-(r / 2) / (r - 1)` times it. -/
theorem fourierCommonWeight_ramification {A : Type} [AddCommGroup A] (r : ℕ) (hr : 2 ≤ r)
    (dη : (A × (Fin 3 → ℤ)) × ℤ →+ ℂ)
    (hη : dη (0, (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)) = -dη ((0, ![0, 1, -1]), 0)) :
    (∀ (l : A × (Fin 3 → ℤ)) (k : ℤ),
      dη (l, (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * k) =
        dη (l, 0) - dη ((0, ![0, 1, -1]), 0) * (k : ℂ) / ((r : ℂ) - 1)) ∧
    dη (0, ((r : ℤ) * ramificationIndex (r : ℤ) (by exact_mod_cast hr)) / (2 * ((r : ℤ) - 1))) =
      -(dη ((0, ![0, 1, -1]), 0) * ((r : ℂ) / 2) / ((r : ℂ) - 1)) := by
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hs := ramificationIndex_natCast (r : ℤ) hr'
  have hs0 := ramificationIndex_ne_zero_of_two_le (r : ℤ) hr'
  generalize ramificationIndex (r : ℤ) (by exact_mod_cast hr) = s at hs hs0 hη ⊢
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  have hrC : (r : ℂ) - 1 ≠ 0 := by
    intro h
    have : (((r : ℤ) - 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
    have := Int.cast_eq_zero.mp this
    omega
  have h1 : (s : ℤ) / ((r : ℤ) - 1) * ((r : ℤ) - 1) = s := by
    refine Int.ediv_mul_cancel ?_
    rw [hs]
    split_ifs
    · exact dvd_refl _
    · exact Dvd.intro_left 2 rfl
  have h2 : ((r : ℤ) * s) / (2 * ((r : ℤ) - 1)) * (2 * ((r : ℤ) - 1)) = r * s := by
    refine Int.ediv_mul_cancel ?_
    rw [hs]
    split_ifs with he
    · obtain ⟨k, hk⟩ := he
      exact ⟨k, by rw [hk]; ring⟩
    · exact ⟨r, by ring⟩
  generalize (s : ℤ) / ((r : ℤ) - 1) = a at h1 ⊢
  generalize ((r : ℤ) * s) / (2 * ((r : ℤ) - 1)) = e at h2 ⊢
  have h1C : (a : ℂ) * ((r : ℂ) - 1) = s := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
  have h2C : (e : ℂ) * (2 * ((r : ℂ) - 1)) = r * s := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h2
  refine ⟨fun l k => ?_, ?_⟩
  · rw [fourierCommonWeight_apply s hs0 dη hη l]
    have h3 : ((a * k : ℤ) : ℂ) / s = (k : ℂ) / ((r : ℂ) - 1) := by
      rw [div_eq_div_iff hsC hrC, Int.cast_mul, ← h1C]
      ring
    rw [h3, mul_div_assoc]
  · rw [fourierCommonWeight_apply s hs0 dη hη 0]
    have h3 : (e : ℂ) / s = ((r : ℂ) / 2) / ((r : ℂ) - 1) := by
      rw [div_div, div_eq_div_iff hsC (mul_ne_zero two_ne_zero hrC)]
      exact h2C
    have h4 : dη (0, 0) = 0 := map_zero dη
    rw [h3, h4, zero_sub, mul_div_assoc]

end HodgeAtoms
