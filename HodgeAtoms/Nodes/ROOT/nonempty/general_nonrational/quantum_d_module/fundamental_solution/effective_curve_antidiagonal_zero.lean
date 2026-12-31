module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

/-- The antidiagonal of the zero effective numerical curve class is `{(0, 0)}`. -/
@[blueprint "effective_curve_antidiagonal_zero"]
theorem effectiveCurveAntidiagonal_zero
    {K : Type*} [Field K] {Y : Scheme} (f : Y ⟶ Spec (.of K)) [IsProper f]
    (ω : AmpleRealDivisorClass Y) :
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses f) :=
      effectiveCurveAntidiagonal f ω
    Finset.antidiagonal (0 : effectiveNumericalCurveClasses f) = {(0, 0)} := by
  classical
  have h := private_decl% (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite f ω)
  have hpos : ∀ m : effectiveNumericalCurveClasses f, m ≠ 0 →
      0 < ampleCurveEnergy f ω m.1 := h.1
  let E : effectiveNumericalCurveClasses f →+ ℝ :=
    (ampleCurveEnergy f ω).comp (effectiveNumericalCurveClasses f).subtype
  have hE : ∀ m : effectiveNumericalCurveClasses f,
      E m = ampleCurveEnergy f ω m.1 := fun m => rfl
  have hposE : ∀ m : effectiveNumericalCurveClasses f, m ≠ 0 → 0 < E m := by
    intro m hm
    rw [hE m]
    exact hpos m hm
  have hnonneg : ∀ m : effectiveNumericalCurveClasses f, 0 ≤ E m := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · exact (hposE m hm).le
  ext ⟨a, b⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton]
  constructor
  · intro hsum
    have ha : a = 0 := by
      by_contra hne
      have hsumE : E a + E b = 0 := by
        have h1 : E (a + b) = E 0 := congrArg E hsum
        rw [map_add] at h1
        simpa using h1
      have h2 := hposE a hne
      have h3 := hnonneg b
      linarith
    have hb : b = 0 := by
      by_contra hne
      have hsumE : E a + E b = 0 := by
        have h1 : E (a + b) = E 0 := congrArg E hsum
        rw [map_add] at h1
        simpa using h1
      have h2 := hposE b hne
      have h3 := hnonneg a
      linarith
    rw [ha, hb]
  · intro h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : b = 0 := congrArg Prod.snd h
    simp [ha, hb]

end HodgeAtoms
