module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.QRR

open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable {k : Type u} [Field k] {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) [IsProper f]
  (A : TauCeti.AlgebraicGeometry.InvertibleSheaf V) (hA : HodgeAtoms.IsAmple V A)

include hA in
theorem ampleEnergy_pos (d : effectiveNumericalCurveClasses f) (hd : d ≠ 0) :
    0 < energyOnEffectiveNumericalClasses f A d := by
  let ω : AmpleRealDivisorClass V :=
    ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩
  have he : ampleCurveEnergy f ω d.1 = energyOnEffectiveNumericalClasses f A d := by
    simp [ampleCurveEnergy, ω, energyOnEffectiveNumericalClasses]
  rw [← he]
  exact (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite f ω).1 d hd

include hA in
/-- An effective numerical curve class splits into two in finitely many ways, and zero in one. -/
theorem exists_splittings :
    ∃ sp : effectiveNumericalCurveClasses f →
        Finset (effectiveNumericalCurveClasses f × effectiveNumericalCurveClasses f),
      (∀ d x, x ∈ sp d ↔ x.1 + x.2 = d) ∧ ∀ x ∈ sp 0, x = (0, 0) := by
  obtain ⟨h0, hfin⟩ := ampleEnergy_nonneg_and_finite f A hA
  have hS : ∀ d : effectiveNumericalCurveClasses f,
      {x : effectiveNumericalCurveClasses f × effectiveNumericalCurveClasses f |
        x.1 + x.2 = d}.Finite := by
    intro d
    refine ((hfin (energyOnEffectiveNumericalClasses f A d + 1)).prod
      (hfin (energyOnEffectiveNumericalClasses f A d + 1))).subset fun x hx => ?_
    have h1 : energyOnEffectiveNumericalClasses f A x.1 +
        energyOnEffectiveNumericalClasses f A x.2 = energyOnEffectiveNumericalClasses f A d := by
      rw [← map_add]
      exact congrArg _ hx
    have h2 := h0 x.1
    have h3 := h0 x.2
    exact ⟨by simp only [Set.mem_ofPred_eq]; linarith, by simp only [Set.mem_ofPred_eq]; linarith⟩
  refine ⟨fun d => (hS d).toFinset, fun d x => Set.Finite.mem_toFinset _, fun x hx => ?_⟩
  have hx' : x.1 + x.2 = 0 := (Set.Finite.mem_toFinset _).mp hx
  have h1 : energyOnEffectiveNumericalClasses f A x.1 +
      energyOnEffectiveNumericalClasses f A x.2 = 0 := by rw [← map_add, hx', map_zero]
  have h2 := h0 x.1
  have h3 := h0 x.2
  refine Prod.ext ?_ ?_
  · by_contra h
    linarith [ampleEnergy_pos f A hA x.1 h]
  · by_contra h
    linarith [ampleEnergy_pos f A hA x.2 h]

end HodgeAtoms.QRR
