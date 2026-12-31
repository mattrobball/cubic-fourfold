module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Hironaka.Scheme.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_public.projectiveBundleOverProjectiveComplexScheme
import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Triangulated.Functor

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity.relative_rees_blowup_isGrothendieckProjective"]
theorem relative_rees_blowup_isGrothendieckProjective
    {X B : AlgebraicGeometry.Scheme}
    (I : X.IdealSheafData)
    (φ : B ⟶ X)
    (hRees : AlgebraicGeometry.IsBlowUp I φ)
    [AlgebraicGeometry.IsLocallyNoetherian X] :
    AlgebraicGeometry.IsGrothendieckProjective φ := by
  obtain ⟨e, he, -⟩ := hRees.exists_iso
    (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp I)
  let _ := AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowUpπ I
  rw [← he]
  exact AlgebraicGeometry.IsGrothendieckProjective.isIso_comp e.hom I.blowUpπ



@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity"]
theorem relative_projectivity
    (X : CategoryTheory.Over
      (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [hX : AlgebraicGeometry.IsProjective X.hom]
    (I : X.left.IdealSheafData)
    (B : AlgebraicGeometry.Scheme)
    (φ : B ⟶ X.left)
    (hRees : AlgebraicGeometry.IsBlowUp I φ) :
    AlgebraicGeometry.IsProjective (φ ≫ X.hom) := by
  let _ : AlgebraicGeometry.IsLocallyNoetherian X.left :=
    (AlgebraicGeometry.isNoetherian_of_isProjective X).toIsLocallyNoetherian
  let _ : AlgebraicGeometry.IsGrothendieckProjective φ :=
    relative_rees_blowup_isGrothendieckProjective I φ hRees
  exact projectiveBundleOverProjectiveComplexScheme X.hom φ

end HodgeAtoms
