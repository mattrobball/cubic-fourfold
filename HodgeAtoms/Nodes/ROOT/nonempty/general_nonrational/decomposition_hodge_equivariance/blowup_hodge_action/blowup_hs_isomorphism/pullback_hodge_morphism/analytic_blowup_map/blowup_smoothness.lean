module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_smoothness"]
theorem blowup_smoothness
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :
    AlgebraicGeometry.Smooth B.hom := by
  let _ : AlgebraicGeometry.Smooth X.hom := hXsmooth
  let _ : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom) := hZsmooth
  obtain ⟨e, he, -⟩ := hblowup.exists_iso
    (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp I)
  have := AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' X.hom I
  rw [← φ.w, ← he, Category.assoc]
  infer_instance

end HodgeAtoms
