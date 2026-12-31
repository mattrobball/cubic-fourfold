module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Analysis.Complex.Basic

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- For a comparison block with coefficients multiplying its entries on the left, every bulk and divisor operator carries related sections to related sections. -/
@[blueprint "HodgeAtoms.finiteSliceHorizontal"]
def finiteSliceHorizontal
    {A H V K L J Ξ : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : K → H) (v : L → V) (ψ : L → K → A)
    (B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (D : Ξ → H ⊗[ℂ] A → H ⊗[ℂ] A) (E : Ξ → V ⊗[ℂ] A → V ⊗[ℂ] A) : Prop :=
  let S (s : K → A) := ∑ k, b k ⊗ₜ[ℂ] s k
  let F (s : K → A) := ∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * ψ i k
  (∀ j s t, B j (S s) = S t → C j (F s) = F t) ∧
    ∀ ξ s t, D ξ (S s) = S t → E ξ (F s) = F t

end HodgeAtoms
