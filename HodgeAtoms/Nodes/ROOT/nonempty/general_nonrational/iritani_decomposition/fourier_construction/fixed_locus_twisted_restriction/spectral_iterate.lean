module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.Logic.Function.Iterate

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {X A : C}

/-- A character retract for a difference remains one after any number of squarings.
Each successive normalization can therefore use the same exponent on its three terms. -/
theorem bigJFixed_spectral_iterate {d : A ⟶ A} {P : Retract X A}
    (h : bigJFixed_spectral_retract d P) (n : ℕ) :
    bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] d) P := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (fun v : A ⟶ A => v ≫ v)^[n] d = u at ih ⊢
    obtain ⟨hi, hr, hu⟩ := (bigJFixed_spectral_retract_iff ..).mp ih
    refine (bigJFixed_spectral_retract_iff ..).mpr
      ⟨by rw [← Category.assoc, hi, zero_comp], by rw [Category.assoc, hr, comp_zero], ?_⟩
    have e : (u + P.r ≫ P.i) ≫ (u + P.r ≫ P.i) = (u ≫ u) + P.r ≫ P.i := by
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hi,
        reassoc_of% hr, zero_comp, comp_zero, zero_add, add_zero, P.retract_assoc]
    rw [← e]
    infer_instance

end HodgeAtoms.Stack
