module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Any additive functor preserves a chosen spectral summand, including
a zero summand when the operator is invertible. -/
theorem bigJFixed_spectral_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X A : C} (d : A ⟶ A) (P : Retract X A) (h : bigJFixed_spectral_retract d P) :
    bigJFixed_spectral_retract (F.map d) (P.map F) := by
  obtain ⟨hi,hr,hiso⟩ := (bigJFixed_spectral_retract_iff ..).mp h
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩
  · rw [Retract.map_i,← F.map_comp,hi,F.map_zero]
  · rw [Retract.map_r,← F.map_comp,hr,F.map_zero]
  · rw [Retract.map_i,Retract.map_r,← F.map_comp,← F.map_add]
    infer_instance

end HodgeAtoms.Stack
