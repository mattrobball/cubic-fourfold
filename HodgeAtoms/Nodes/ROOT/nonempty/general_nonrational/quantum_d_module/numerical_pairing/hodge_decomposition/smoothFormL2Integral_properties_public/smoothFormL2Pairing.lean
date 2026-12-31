module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.smoothFormL2Integral_properties
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms


universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X]

local notation "A" => Subtype.val (smoothKForms (E := E) X)

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ, E) x))

attribute [local instance] borel


/-- The L² Hermitian form on smooth complex-valued forms. -/
noncomputable def smoothFormL2Pairing (k : ℕ) : A k →ₗ⋆[ℂ] A k →ₗ[ℂ] ℂ :=
  let h := smoothFormL2Integral_properties g k
  let e : A k ≃ₗ[ℂ] TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k :=
    smoothKFormsToSmoothFormEquiv (E := E) X k
  have e_add (α β : A k) : e (α + β) = e α + e β := e.map_add α β
  have e_smul (c : ℂ) (α : A k) : e (c • α) = c • e α := e.map_smul c α
  let Q : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k → TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ k → ℂ :=
    smoothFormL2Integral g k
  { toFun := fun α =>
      { toFun := fun β => Q (e α) (e β)
        map_add' := by
          intro β γ
          calc
            Q (e α) (e (β + γ)) =
                Q (e α) (e β + e γ) :=
              congrArg (Q (e α)) (e_add β γ)
            _ = Q (e α) (e β) +
                Q (e α) (e γ) := h.1 (e α) (e β) (e γ)
        map_smul' := by
          intro c β
          calc
            Q (e α) (e (c • β)) =
                Q (e α) (c • e β) :=
              congrArg (Q (e α)) (e_smul c β)
            _ = c * Q (e α) (e β) := h.2.1 (e α) c (e β)
 }
    map_add' := by
      intro α β
      apply LinearMap.ext
      intro γ
      calc
        Q (e (α + β)) (e γ) =
            Q (e α + e β) (e γ) :=
          congrArg (fun η => Q η (e γ)) (e_add α β)
        _ = Q (e α) (e γ) +
            Q (e β) (e γ) := h.2.2.1 (e α) (e β) (e γ)
    map_smul' := by
      intro c α
      apply LinearMap.ext
      intro β
      calc
        Q (e (c • α)) (e β) =
            Q (c • e α) (e β) :=
          congrArg (fun η => Q η (e β)) (e_smul c α)
        _ = star c * Q (e α) (e β) :=
          h.2.2.2.1 c (e α) (e β) }

end HodgeAtoms
