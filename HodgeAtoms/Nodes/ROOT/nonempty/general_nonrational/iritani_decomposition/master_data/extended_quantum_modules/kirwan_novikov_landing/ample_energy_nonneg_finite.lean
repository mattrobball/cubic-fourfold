module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The energy of an ample invertible sheaf on a proper scheme over a field is nonnegative on
effective numerical curve classes and has finite sublevel sets. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite"]
theorem ampleEnergy_nonneg_and_finite
    {k : Type u} [Field k] {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf V) (hA : HodgeAtoms.IsAmple V A) :
    (∀ a, 0 ≤ energyOnEffectiveNumericalClasses f A a) ∧
      ∀ B : ℝ, {a | energyOnEffectiveNumericalClasses f A a < B}.Finite := by
  let ω : AmpleRealDivisorClass V :=
    ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩
  have he : ∀ m : effectiveNumericalCurveClasses f,
      ampleCurveEnergy f ω m.1 = energyOnEffectiveNumericalClasses f A m := by
    intro m
    simp [ampleCurveEnergy, ω, energyOnEffectiveNumericalClasses]
  obtain ⟨hpos, hfin⟩ := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite f ω
  refine ⟨fun a => ?_, fun B => ?_⟩
  · by_cases h : a = 0
    · simp [h]
    · rw [← he]
      exact (hpos a h).le
  · simpa only [he] using hfin B

end HodgeAtoms
