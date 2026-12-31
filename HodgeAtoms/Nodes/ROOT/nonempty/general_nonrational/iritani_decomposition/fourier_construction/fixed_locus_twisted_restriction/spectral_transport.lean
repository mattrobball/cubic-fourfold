module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack


/-- Conjugating a spectral splitting transports all three separation tests. -/
theorem bigJFixed_spectral_transport {C : Type*} [Category* C] [Preadditive C]
    {X Y Z : C} (P : Retract X Y) (e : Z ≅ Y) (d : Y ⟶ Y)
    (h : bigJFixed_spectral_retract d P) :
    bigJFixed_spectral_retract (e.hom ≫ d ≫ e.inv) (P.trans e.symm.retract) := by
  obtain ⟨i,r,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp h
  refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩
  · change (P.i ≫ e.inv) ≫ e.hom ≫ d ≫ e.inv = 0
    rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,i,zero_comp]
  · change (e.hom ≫ d ≫ e.inv) ≫ e.hom ≫ P.r = 0
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,r,comp_zero]
  · change IsIso ((e.hom ≫ d ≫ e.inv) + (e.hom ≫ P.r) ≫ P.i ≫ e.inv)
    rw [Category.assoc,← Preadditive.comp_add,← Category.assoc P.r,← Preadditive.add_comp]
    infer_instance

end HodgeAtoms.Stack
