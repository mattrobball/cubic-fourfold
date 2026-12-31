module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric

public section

open scoped Manifold

namespace HodgeAtoms

/-- The complex coefficient map in the normalization predicate can be cancelled. -/
@[blueprint "normalized_fubini_study_metric.real_pullback"]
theorem normalizedFubiniStudyMetric_real_pullback {n : ℕ}
    (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n))
    (hFS : IsNormalizedFubiniStudyMetric G) :
    (G : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) ℝ 2) =
      TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n)
        (((Real.pi)⁻¹ • SymplecticGeometry.fubiniStudyForm n :
          TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) _) :
          TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) _ ℝ 2) := by
  change TauCeti.RoughForm.mapCoeff Complex.ofRealCLM _ = _ at hFS
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  apply Complex.ofReal_injective
  have h := congrArg (fun φ => φ x v) hFS
  simpa only [TauCeti.RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply] using h

end HodgeAtoms
