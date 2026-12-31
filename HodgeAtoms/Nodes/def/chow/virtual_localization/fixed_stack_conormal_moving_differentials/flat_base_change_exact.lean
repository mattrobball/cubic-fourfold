module

public import Mathlib.RingTheory.Flat.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

section FlatBaseChangeExact

variable {A A' C M : Type*} [CommRing A] [CommRing A'] [Algebra A A']
  [AddCommGroup C] [Module A C] [AddCommGroup M] [Module A M]

/-- Flat base change preserves the three chart-level exactness conditions for
`fixedStackConormalMovingDifferentials`:
(1) vanishing of the weight-zero projector `P_C = 0`,
(2) injectivity of the conormal differential `d : C →ₗ[A] M`, and
(3) `ker P_M ⊆ range d` (when `P_M ∘ d = 0`). -/
theorem flat_base_change_conormal_exact [Module.Flat A A']
    (d : C →ₗ[A] M) (P_C : C →ₗ[A] C) (P_M : M →ₗ[A] M)
    (hPC : P_C = 0)
    (hComm : P_M.comp d = 0)
    (hInj : Function.Injective d)
    (hKer : ∀ u : M, P_M u = 0 → u ∈ LinearMap.range d) :
    LinearMap.lTensor A' P_C = 0 ∧
      Function.Injective (LinearMap.lTensor A' d) ∧
      ∀ u : A' ⊗[A] M, LinearMap.lTensor A' P_M u = 0 →
        u ∈ LinearMap.range (LinearMap.lTensor A' d) := by
  refine ⟨?_, ?_, ?_⟩
  · subst hPC
    ext a c
    simp
  · exact Module.Flat.lTensor_preserves_injective_linearMap d hInj
  · have hEx : Function.Exact d P_M := by
      intro u
      constructor
      · exact hKer u
      · rintro ⟨c, rfl⟩
        exact congrArg (fun f : C →ₗ[A] M => f c) hComm
    have hEx' : Function.Exact (LinearMap.lTensor A' d) (LinearMap.lTensor A' P_M) :=
      Module.Flat.lTensor_exact A' hEx
    intro u hu
    exact (hEx' u).mp hu

/-- Transfer the three flat-base-change exactness conclusions along bijections `eC` and `eM`
intertwining `LinearMap.lTensor A' P_C`, `LinearMap.lTensor A' d`, and `LinearMap.lTensor A' P_M`
with `P_C'`, `d'`, and `P_M'`. -/
theorem flat_base_change_conormal_exact_equiv [Module.Flat A A']
    {C' M' : Type*} [Zero C'] [Zero M']
    (d : C →ₗ[A] M) (P_C : C →ₗ[A] C) (P_M : M →ₗ[A] M)
    (hPC : P_C = 0)
    (hComm : P_M.comp d = 0)
    (hInj : Function.Injective d)
    (hKer : ∀ u : M, P_M u = 0 → u ∈ LinearMap.range d)
    (eC : C' ≃ A' ⊗[A] C) (eM : M' ≃ A' ⊗[A] M)
    (heC0 : eC 0 = 0) (heM0 : eM 0 = 0)
    (d' : C' → M') (P_C' : C' → C') (P_M' : M' → M')
    (hPC' : ∀ s, eC (P_C' s) = LinearMap.lTensor A' P_C (eC s))
    (hd' : ∀ s, eM (d' s) = LinearMap.lTensor A' d (eC s))
    (hPM' : ∀ u, eM (P_M' u) = LinearMap.lTensor A' P_M (eM u)) :
    (∀ s : C', P_C' s = 0) ∧
      Function.Injective d' ∧
      ∀ u : M', P_M' u = 0 → ∃ s : C', d' s = u := by
  obtain ⟨h0, h1, h2⟩ := flat_base_change_conormal_exact (A' := A') d P_C P_M hPC hComm hInj hKer
  refine ⟨?_, ?_, ?_⟩
  · intro s
    apply eC.injective
    rw [hPC' s, h0, LinearMap.zero_apply, heC0]
  · intro s₁ s₂ hs
    apply eC.injective
    apply h1
    rw [← hd' s₁, ← hd' s₂, hs]
  · intro u hu
    have hu' : LinearMap.lTensor A' P_M (eM u) = 0 := by
      rw [← hPM' u, hu, heM0]
    obtain ⟨t, ht⟩ := h2 (eM u) hu'
    refine ⟨eC.symm t, ?_⟩
    apply eM.injective
    rw [hd', Equiv.apply_symm_apply, ht]

end FlatBaseChangeExact

end HodgeAtoms
