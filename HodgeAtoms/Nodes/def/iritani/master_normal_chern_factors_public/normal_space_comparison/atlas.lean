module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Complex.Basic

public section

open Bundle

namespace HodgeAtoms

/-- Continuous fibrewise linear equivalences compose: if `E₁` is continuously
isomorphic to `E₂` and `E₂` to `E₃` over the same base and model fibre, then
`E₁` is continuously isomorphic to `E₃`. -/
theorem exists_continuousLinearEquiv_trans
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E₁ E₂ E₃ : T → Type)
    [∀ t, AddCommGroup (E₁ t)] [∀ t, Module ℂ (E₁ t)]
    [∀ t, TopologicalSpace (E₁ t)] [TopologicalSpace (Bundle.TotalSpace F E₁)]
    [∀ t, AddCommGroup (E₂ t)] [∀ t, Module ℂ (E₂ t)]
    [∀ t, TopologicalSpace (E₂ t)] [TopologicalSpace (Bundle.TotalSpace F E₂)]
    [∀ t, AddCommGroup (E₃ t)] [∀ t, Module ℂ (E₃ t)]
    [∀ t, TopologicalSpace (E₃ t)] [TopologicalSpace (Bundle.TotalSpace F E₃)]
    (φ₁₂ : ∀ t, E₁ t ≃L[ℂ] E₂ t)
    (hφ₁₂ : Continuous fun v : Bundle.TotalSpace F E₁ =>
      Bundle.TotalSpace.mk' F v.proj (φ₁₂ v.proj v.snd))
    (φ₂₃ : ∀ t, E₂ t ≃L[ℂ] E₃ t)
    (hφ₂₃ : Continuous fun v : Bundle.TotalSpace F E₂ =>
      Bundle.TotalSpace.mk' F v.proj (φ₂₃ v.proj v.snd)) :
    ∃ φ : ∀ t, E₁ t ≃L[ℂ] E₃ t,
      Continuous fun v : Bundle.TotalSpace F E₁ =>
        Bundle.TotalSpace.mk' F v.proj (φ v.proj v.snd) := by
  refine ⟨fun t => (φ₁₂ t).trans (φ₂₃ t), ?_⟩
  have hcomp : (fun v : Bundle.TotalSpace F E₁ =>
        Bundle.TotalSpace.mk' F v.proj ((φ₁₂ v.proj).trans (φ₂₃ v.proj) v.snd)) =
      (fun w : Bundle.TotalSpace F E₂ =>
        Bundle.TotalSpace.mk' F w.proj (φ₂₃ w.proj w.snd)) ∘
        (fun v : Bundle.TotalSpace F E₁ =>
          Bundle.TotalSpace.mk' F v.proj (φ₁₂ v.proj v.snd)) := by
    funext v
    rfl
  rw [hcomp]
  exact hφ₂₃.comp hφ₁₂

end HodgeAtoms
