module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The Laurent support of a family of parameters passes to its image under an algebra
automorphism of the coefficient ring that preserves the vanishing of coefficient functionals, for
general cone-bulk completion data. -/
theorem IritaniParameterLaurentSupport.transport
    {R : Type} [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    {GS : ℤ → Submodule R (blowupLaurent R (r : ℤ)).1}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R (blowupLaurent R (r : ℤ)).1 GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A] (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    (σ : A ≃ₐ[R] A)
    {ιX ιZ : Type*} (τ τ' : ιX → A) (ς ς' : Fin (r - 1) → ιZ → A)
    (hτ : ∀ l, τ' l = σ (τ l)) (hς : ∀ j l, ς' j l = σ (ς j l))
    (hσs : letI : CommRing (blowupLaurent R (r : ℤ)).1 := (blowupLaurent R (r : ℤ)).2.1
      letI : Algebra R (blowupLaurent R (r : ℤ)).1 := (blowupLaurent R (r : ℤ)).2.2.1
      ∀ (f : (blowupLaurent R (r : ℤ)).1 →ₗ[R] R) c mb x,
        (∀ mb', f (coneBulkCoefficient data c mb' (e x)) = 0) →
        f (coneBulkCoefficient data c mb (e (σ x))) = 0)
    (h : IritaniParameterLaurentSupport r hr data e τ ς) :
    IritaniParameterLaurentSupport r hr data e τ' ς' := by
  refine ⟨fun l c mb k hk => ?_, fun j l c mb k hk => ?_⟩
  · rw [hτ l]
    exact hσs _ _ _ _ fun mb' => h.baseLaurent l c mb' k hk
  · rw [hς j l]
    exact hσs _ _ _ _ fun mb' => h.centerLaurent j l c mb' k hk

end HodgeAtoms
