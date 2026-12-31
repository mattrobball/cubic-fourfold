module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api

/-! # A class has finitely many splittings into two effective classes -/

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

/-- **A class splits in finitely many ways.** A degree two homology class of a smooth projective complex variety is the
sum of two effective classes in only finitely many ways. -/
theorem effective_splittings_finite (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    {δ | δ ∈ projectiveEffectiveCurveHomology Y.over ∧ β - δ ∈ projectiveEffectiveCurveHomology Y.over}.Finite := by
  by_cases hβ : β ∈ projectiveEffectiveCurveHomology Y.over
  · let : Y.scheme.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
    have : IsGrothendieckProjective (Y.scheme ↘ Spec (.of ℂ)) :=
      smoothProjectiveComplexVariety_isGrothendieckProjective Y
    obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ Y.scheme
    let ω : AmpleRealDivisorClass Y.scheme :=
      { count := 1
        count_pos := Nat.one_pos
        lineBundle := fun _ => A
        lineBundle_ample := fun _ => hA
        coefficient := fun _ => 1
        coefficient_pos := fun _ => zero_lt_one }
    refine Set.Finite.subset (Set.Finite.image Subtype.val
      (homologicalAmpleEnergy_finite_sublevel Y ω (homologicalAmpleEnergy Y ω ⟨β, hβ⟩ + 1))) ?_
    rintro β₁ ⟨h1, h2⟩
    have heq : (⟨β, hβ⟩ : ↥(projectiveEffectiveCurveHomology Y.over)) = ⟨β₁, h1⟩ + ⟨β - β₁, h2⟩ :=
      Subtype.ext (add_sub_cancel β₁ β).symm
    have hE : homologicalAmpleEnergy Y ω ⟨β, hβ⟩ =
        homologicalAmpleEnergy Y ω ⟨β₁, h1⟩ + homologicalAmpleEnergy Y ω ⟨β - β₁, h2⟩ := by
      rw [heq, map_add]
    have hnn := homologicalAmpleEnergy_nonneg Y ω ⟨β - β₁, h2⟩
    refine ⟨⟨β₁, h1⟩, ?_, rfl⟩
    show homologicalAmpleEnergy Y ω ⟨β₁, h1⟩ < homologicalAmpleEnergy Y ω ⟨β, hβ⟩ + 1
    linarith
  · refine Set.finite_empty.subset fun δ h => hβ ?_
    rw [← add_sub_cancel δ β]
    exact add_mem h.1 h.2

end HodgeAtoms
