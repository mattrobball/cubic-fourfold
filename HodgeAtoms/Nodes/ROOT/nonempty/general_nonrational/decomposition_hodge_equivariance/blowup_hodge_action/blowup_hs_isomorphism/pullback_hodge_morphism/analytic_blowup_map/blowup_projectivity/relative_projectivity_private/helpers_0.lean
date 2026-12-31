module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Hironaka.Scheme.BlowUp.ProductCenter
public import Hironaka.Scheme.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
public import Mathlib.Order.SuccPred.Fin

public section

open CategoryTheory

namespace HodgeAtoms


@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity.projectiveBundleOverProjectiveComplexScheme.closed_projective_space_grothendieck"]
theorem closedProjectiveSpaceGrothendieck
    (n : ℕ) {Y : AlgebraicGeometry.Scheme}
    (i : Y ⟶ ProjectiveSpace (Fin (n + 1))
      (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsClosedImmersion i] :
    AlgebraicGeometry.IsGrothendieckProjective
      (i ≫ ProjectiveSpace.toBase (Fin (n + 1))
        (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) := by
  have hProj : AlgebraicGeometry.IsProjective
      (i ≫ ProjectiveSpace.toBase (Fin (n + 1))
        (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) :=
    ⟨⟨{ ambientDimension := n, immersion := i, immersion_toBase := rfl }⟩⟩
  exact HodgeAtoms.projectiveToGrothendieckProjective _



end HodgeAtoms
