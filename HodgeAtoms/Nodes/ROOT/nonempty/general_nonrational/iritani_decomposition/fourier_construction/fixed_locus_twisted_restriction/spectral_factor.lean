module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.Logic.Function.Iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {X A W : C}

/-- A map killed by the operator of a character retract factors through
the projector of the retract. -/
theorem bigJFixed_spectral_factor {d : A ⟶ A} {P : Retract X A}
    (h : bigJFixed_spectral_retract d P) {x : A ⟶ W} (hx : d ≫ x = 0) :
    x = P.r ≫ P.i ≫ x := by
  obtain ⟨-, h₂, h₃⟩ := (bigJFixed_spectral_retract_iff d P).1 h
  have := h₃
  refine (cancel_epi (d + P.r ≫ P.i)).1 ?_
  simp only [Preadditive.add_comp, Category.assoc, hx, reassoc_of% h₂, zero_comp, zero_add,
    P.retract_assoc]

/-- A map killed by an endomorphism is killed by its repeated squares. -/
theorem bigJFixed_iterate_square_kill (d : A ⟶ A) (x : A ⟶ W) (n : ℕ) (h : d ≫ x = 0) :
    (fun v : A ⟶ A => v ≫ v)^[n] d ≫ x = 0 := by
  induction n generalizing d with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (d ≫ d) (by rw [Category.assoc, h, comp_zero])

end HodgeAtoms.Stack
