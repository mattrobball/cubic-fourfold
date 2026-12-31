module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- A spectral summand may be replaced by an isomorphic object: the new inclusion and
projection are the old ones composed with the isomorphism. -/
theorem bigJFixed_spectral_summand_iso {C : Type*} [Category* C] [Preadditive C]
    {X X' A : C} (d : A ⟶ A) (P : Retract X A) (e : X ≅ X')
    (h : bigJFixed_spectral_retract d P) :
    ∃ P' : Retract X' A, P'.i = e.inv ≫ P.i ∧ P'.r = P.r ≫ e.hom ∧
      bigJFixed_spectral_retract d P' := by
  obtain ⟨hi, hr, hu⟩ := (bigJFixed_spectral_retract_iff ..).mp h
  have hret : (e.inv ≫ P.i) ≫ P.r ≫ e.hom = 𝟙 X' := by
    rw [Category.assoc, P.retract_assoc, e.inv_hom_id]
  refine ⟨⟨e.inv ≫ P.i, P.r ≫ e.hom, hret⟩, rfl, rfl,
    (bigJFixed_spectral_retract_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
  · change (e.inv ≫ P.i) ≫ d = 0
    rw [Category.assoc, hi, comp_zero]
  · change d ≫ P.r ≫ e.hom = 0
    rw [← Category.assoc, hr, zero_comp]
  · change IsIso (d + (P.r ≫ e.hom) ≫ e.inv ≫ P.i)
    rw [Category.assoc, e.hom_inv_id_assoc]
    exact hu

end HodgeAtoms.Stack
