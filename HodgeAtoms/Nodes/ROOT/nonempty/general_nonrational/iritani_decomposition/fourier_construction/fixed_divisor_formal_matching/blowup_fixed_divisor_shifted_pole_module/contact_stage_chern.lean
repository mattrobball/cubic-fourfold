module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.stage_chern_restriction
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public section

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))

/-- The insertion map in the descendant coefficient sends an equivariant
first Chern class to the ordinary Chern class of the associated stage line. -/
theorem borelStageRestriction_equivariantFirstChernClass (s : ℕ) (hs : 2 ≤ s) {d : ℕ}
    [T2Space (borelApproximation Y s)] [SecondCountableTopology (borelApproximation Y s)]
    [CompactSpace (borelApproximation Y s)] [ChartedSpace (Fin d → ℂ) (borelApproximation Y s)]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (borelApproximation Y s)]
    [(borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω] :
    borelStageRestriction Y s (DirectSum.lof ℂ ℕ (borelRingFamily Y) 2
      (equivariantFirstChernClass Y L ρ h₁ hₘ hc)) =
    DirectSum.lof ℂ ℕ (borelStageFamily Y s) 2
      (complexIntegralClass (borelApproximation Y s) 2
        (integralFirstChernClass d (borelApproximation Y s)
          (borelAssociatedLineBundle Y L ρ h₁ hₘ hc s).Fiber)) := by
  rw [borelStageRestriction_of]
  apply congrArg (DirectSum.lof ℂ ℕ (borelStageFamily Y s) 2)
  have h := singularCohomologyMap_stage_firstChernClass L ρ h₁ hₘ hc s hs (d := d)
  by_cases hle : s ≤ 2
  · obtain rfl := le_antisymm hle hs
    rw [borelStageComponent_of_le hle]
    rw [finiteModelInclusion_self, TopCat.singularCohomologyMap_id] at h ⊢
    exact h.symm
  · rw [borelStageComponent_of_lt hle]
    exact (LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective _
      (finiteBorelCohomologyStability Y 2 s 2 hs (by omega)))).mpr h.symm

end HodgeAtoms
