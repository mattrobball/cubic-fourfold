module
public import Mathlib.Basic.Complex.Basic


public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty

public section

/-- For a projective complex scheme `X`, an ideal sheaf `I` on `X`, and any morphism
`φ : B ⟶ X` satisfying Hironaka's `IsBlowUp I φ`, the composite `B ⟶ X ⟶ Spec ℂ`
is projective in the finite-dimensional projective-presentation sense. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.projectivity_over_C"]
theorem projectivity_over_C
    {X B : AlgebraicGeometry.Scheme.{0}}
    (π : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    [hπ : AlgebraicGeometry.IsProjective π]
    (I : X.IdealSheafData)
    (φ : B ⟶ X)
    (hφ : AlgebraicGeometry.IsBlowUp I φ) :
    AlgebraicGeometry.IsProjective (CategoryTheory.CategoryStruct.comp φ π) := by
  let XOver : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    CategoryTheory.Over.mk π
  exact @HodgeAtoms.relative_projectivity XOver hπ I B φ hφ
