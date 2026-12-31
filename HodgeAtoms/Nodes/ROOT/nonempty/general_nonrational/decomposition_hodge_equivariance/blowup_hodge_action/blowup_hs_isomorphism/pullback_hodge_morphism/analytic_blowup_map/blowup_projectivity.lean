module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_public.projectiveBundleOverProjectiveComplexScheme
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Triangulated.Functor

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity"]
theorem blowup_projectivity
    {X : CategoryTheory.Over
      (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.IsProjective X.hom]
    (I : X.left.IdealSheafData) :
      AlgebraicGeometry.IsGrothendieckProjective I.blowUpπ ∧
      AlgebraicGeometry.IsProjective (I.blowUpπ ≫ X.hom) := by
  have hnoetherian : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  have hlocal : AlgebraicGeometry.IsLocallyNoetherian X.left :=
    hnoetherian.toIsLocallyNoetherian
  have hrelative : AlgebraicGeometry.IsGrothendieckProjective I.blowUpπ :=
    @AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowUpπ X.left I hlocal
  refine ⟨hrelative, ?_⟩
  exact @HodgeAtoms.projectiveBundleOverProjectiveComplexScheme
    X.left I.blowUp X.hom inferInstance I.blowUpπ hrelative

end HodgeAtoms

