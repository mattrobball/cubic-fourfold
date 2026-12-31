module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {n : ℕ} {A : C}

/-- Specialize the normalization property to natural scalars. -/
theorem bigJFixed_equivariant_normalization_iff (B : Fin (n+1) → C) (Z : Fin n → C)
    (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i, A ⟶ B i) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j) :
    bigJFixed_equivariant_normalization B Z x d e r b c ↔
    ∀ σ : ∀ X : C, X ⟶ X,
      (∀ {X Y : C} (f : X ⟶ Y), σ X ≫ f = f ≫ σ Y) →
      (∀ X : C, σ (X⟦(1 : ℤ)⟧) = (σ X)⟦(1 : ℤ)⟧') →
      bigJFixed_weight_normalization B Z (x - σ A) (fun i => d i - σ (B i))
        (fun j => e j - σ (Z j)) r b c := Iff.rfl

end HodgeAtoms.Stack
