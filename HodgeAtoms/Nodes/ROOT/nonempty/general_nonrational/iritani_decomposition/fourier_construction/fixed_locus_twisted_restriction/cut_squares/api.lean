module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_squares
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_squares

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasShift C ℤ] {A B D Z : C}

/-- Expand equivariance of the signed binary normalization. -/
theorem bigJFixed_cut_squares_iff (l : A ⟶ B) (r : A ⟶ D) (b : B ⟶ Z) (c : D ⟶ Z)
    (δ : Z ⟶ A⟦(1 : ℤ)⟧) (x : A ⟶ A) (d : B ⟶ B) (e : D ⟶ D) (z : Z ⟶ Z) :
    bigJFixed_cut_squares l r b c δ x d e z ↔
    x ≫ l = l ≫ d ∧ x ≫ r = r ≫ e ∧ d ≫ b = b ≫ z ∧ e ≫ c = c ≫ z ∧
      z ≫ δ = δ ≫ x⟦(1 : ℤ)⟧' := Iff.rfl

end HodgeAtoms.Stack
