module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The signed triangle for the last cut of an ordered star restricts to the chosen
summands when the prefix has already undergone one squaring per preceding cut. -/
theorem bigJFixed_weight_binary (n : ℕ) {A B D Z X Y V : C}
    [HasBinaryBiproduct B D] [HasBinaryBiproduct X Y]
    {l : A ⟶ B} {r : A ⟶ D} {b : B ⟶ Z} {c : D ⟶ Z} {δ : Z ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift l r) (biprod.fst ≫ b - biprod.snd ≫ c) δ ∈ distTriang C)
    (x : A ⟶ A) (d : B ⟶ B) (e : D ⟶ D) (z : Z ⟶ Z)
    (hl : x ≫ l = l ≫ d) (hr : x ≫ r = r ≫ e)
    (hb : d ≫ b = b ≫ z) (hc : e ≫ c = c ≫ z) (hw : z ≫ δ = δ ≫ x⟦(1 : ℤ)⟧')
    (P : Retract X B) (Q : Retract Y D) (N : Retract V Z)
    (hP : bigJFixed_spectral_retract ((fun u : B ⟶ B => u ≫ u)^[n] d) P) (hQ : bigJFixed_spectral_retract e Q)
    (hN : bigJFixed_spectral_retract z N) :
    ∃ (W : C) (M : Retract W A) (w : V ⟶ W⟦(1 : ℤ)⟧),
      bigJFixed_spectral_retract ((fun u : A ⟶ A => u ≫ u)^[n+1] x) M ∧
      M.i ≫ l = (M.i ≫ l ≫ P.r) ≫ P.i ∧ M.i ≫ r = (M.i ≫ r ≫ Q.r) ≫ Q.i ∧
      Triangle.mk (biprod.lift (M.i ≫ l ≫ P.r) (M.i ≫ r ≫ Q.r))
        (biprod.fst ≫ P.i ≫ b ≫ N.r - biprod.snd ≫ Q.i ≫ c ≫ N.r) w ∈ distTriang C := by
  induction n generalizing x d e z with
  | zero => exact bigJFixed_spectral_binary h x d e z hl hr hb hc hw P Q N hP hQ hN
  | succ n ih =>
    refine ih (x ≫ x) (d ≫ d) (e ≫ e) (z ≫ z) ?_ ?_ ?_ ?_ ?_ hP
      (bigJFixed_spectral_iterate hQ 1) (bigJFixed_spectral_iterate hN 1)
    · rw [Category.assoc, hl, ← Category.assoc, hl, Category.assoc]
    · rw [Category.assoc, hr, ← Category.assoc, hr, Category.assoc]
    · rw [Category.assoc, hb, ← Category.assoc, hb, Category.assoc]
    · rw [Category.assoc, hc, ← Category.assoc, hc, Category.assoc]
    · rw [Functor.map_comp, Category.assoc, hw, ← Category.assoc, hw, Category.assoc]

end HodgeAtoms.Stack
