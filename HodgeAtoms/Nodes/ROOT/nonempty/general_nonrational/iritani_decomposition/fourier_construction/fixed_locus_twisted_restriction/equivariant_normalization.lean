module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {n : ℕ} {A : C}

/-- The same restrictions on an ordered curve give spectral normalization for every scalar commuting with shift. -/
def bigJFixed_equivariant_normalization (B : Fin (n+1) → C) (Z : Fin n → C)
    (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i, A ⟶ B i) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j) : Prop :=
  ∀ σ : ∀ X : C, X ⟶ X,
    (∀ {X Y : C} (f : X ⟶ Y), σ X ≫ f = f ≫ σ Y) →
    (∀ X : C, σ (X⟦(1 : ℤ)⟧) = (σ X)⟦(1 : ℤ)⟧') →
    bigJFixed_weight_normalization B Z (x - σ A) (fun i => d i - σ (B i))
      (fun j => e j - σ (Z j)) r b c

end HodgeAtoms.Stack
