module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.Noetherian
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Composite.Iso
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.ProjectiveBundle.BlowUp

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The composite of two blow-ups over a Noetherian base is projective. -/
theorem isGrothendieckProjective_comp_of_isBlowUp {P W Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian P]
    {I : P.IdealSheafData} {ρ : W ⟶ P} (hρ : IsBlowUp I ρ) {K : W.IdealSheafData}
    {π : Z ⟶ W} (hπ : IsBlowUp K π) : IsGrothendieckProjective (π ≫ ρ) := by
  obtain ⟨e, he, -⟩ := hρ.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp I)
  have hK := hπ.comp_iso e
  obtain ⟨e', he', -⟩ := hK.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp (K.comap e.inv))
  obtain ⟨L, -, f, hf, -⟩ := Scheme.IdealSheafData.blowUp.exists_comp_iso I (K.comap e.inv)
  have h : π ≫ ρ = (e'.hom ≫ f.hom) ≫ L.blowUpπ := by
    rw [Category.assoc, hf, ← Category.assoc, he', Category.assoc, he]
  rw [h]
  have := L.isProjective_blowUpπ
  exact IsGrothendieckProjective.isIso_comp _ _

end HodgeAtoms
