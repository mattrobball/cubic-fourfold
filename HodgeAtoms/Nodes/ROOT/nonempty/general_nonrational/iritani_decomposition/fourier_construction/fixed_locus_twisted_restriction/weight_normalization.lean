module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Logic.Function.Iterate

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {n : ℕ} {A : C}

/-- Ordered normalization on the selected character. The summand on the glued object
may be generalized, with one squaring of the difference per node. Its restriction
to every component is induced by the original restriction. -/
def bigJFixed_weight_normalization (B : Fin (n+1) → C) (Z : Fin n → C)
    (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i, A ⟶ B i) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j) : Prop :=
  (∀ i, x ≫ r i = r i ≫ d i) ∧
  ∀ (F : Fin (n+1) → C) (N : Fin n → C)
    (P : ∀ i, Retract (F i) (B i)) (Q : ∀ j, Retract (N j) (Z j)),
    (∀ i, bigJFixed_spectral_retract (d i) (P i)) →
    (∀ j, bigJFixed_spectral_retract (e j) (Q j)) →
    ∃ (W : C) (M : Retract W A) (s : ∀ i, W ⟶ F i) (δ : (⨁ N) ⟶ W⟦(1 : ℤ)⟧),
      bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] x) M ∧
      (∀ i, M.i ≫ r i = s i ≫ (P i).i) ∧
      Triangle.mk (biproduct.lift s) (biproduct.lift fun j =>
        biproduct.π F 0 ≫ (P 0).i ≫ b j ≫ (Q j).r -
          biproduct.π F j.succ ≫ (P j.succ).i ≫ c j ≫ (Q j).r) δ ∈ distTriang C

end HodgeAtoms.Stack
