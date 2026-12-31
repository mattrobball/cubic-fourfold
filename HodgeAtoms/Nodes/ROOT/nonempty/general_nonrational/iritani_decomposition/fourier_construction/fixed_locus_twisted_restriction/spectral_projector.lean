module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Spectrality only depends on the projector of the splitting. -/
theorem bigJFixed_spectral_projector {C : Type*} [Category* C] [Preadditive C]
    {A X Y : C} {d : A ⟶ A} {P : Retract X A} {Q : Retract Y A}
    (h : bigJFixed_spectral_retract d P) (e : P.r ≫ P.i = Q.r ≫ Q.i) :
    bigJFixed_spectral_retract d Q := by
  obtain ⟨hi,hr,hiso⟩ := (bigJFixed_spectral_retract_iff ..).mp h
  rw [e] at hiso
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,hiso⟩
  · have eq : (Q.r ≫ Q.i) ≫ d = 0 := by rw [← e,Category.assoc,hi,comp_zero]
    simpa using congrArg (fun f => Q.i ≫ f) eq
  · have eq : d ≫ Q.r ≫ Q.i = 0 := by rw [← e,← Category.assoc,hr,zero_comp]
    simpa using congrArg (fun f => f ≫ Q.r) eq

end HodgeAtoms.Stack
