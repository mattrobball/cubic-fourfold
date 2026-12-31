module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack


/-- The vanishing and invertibility tests for a projector give
the spectral condition on any of its splittings. -/
theorem bigJFixed_character_retract {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} (P : Retract X Y) (d e : Y ⟶ Y) (he : P.r ≫ P.i = e)
    (h : e ≫ d = 0 ∧ d ≫ e = 0 ∧ IsIso (d + e)) : bigJFixed_spectral_retract d P := by
  subst e
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,h.2.2⟩
  · simpa only [← Category.assoc,P.retract,Category.id_comp,comp_zero] using congrArg (P.i ≫ ·) h.1
  · simpa only [Category.assoc,P.retract,Category.comp_id,zero_comp] using congrArg (· ≫ P.r) h.2.1

end HodgeAtoms.Stack
