module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- The class `c₁(T_Y) ∈ H²(Y(ℂ); ℂ)`: the image of the rational first Chern class of the tangent
bundle from `tangentFirstChernClass` under the coefficient map of `complexCoefficients`, read in
`Singular.Cohomology` through the existing ULift and Betti cochain comparisons. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class"]
noncomputable def complexifiedTangentChernClass (Y : SmoothProjectiveComplexVariety) :
    Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 2 :=
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let compareQ :
      ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) ≃ₗ[ℚ]
        Singular.Cohomology ℚ T 2 :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 2).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
  let compareC :
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) ≃ₗ[ℂ]
        Singular.Cohomology ℂ T 2 :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let cQ : Singular.Cohomology ℚ T 2 := (tangentFirstChernClass Y.over N).2.1
  let cLift := (actualComplexPointSingularCohomologyULiftIso Y.over ℚ 2).toLinearEquiv.symm
    (compareQ.symm cQ)
  ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 2).toLinearEquiv.trans compareC)
    ((complexCoefficients (ComplexPoint Y.over) 2).1.1 cLift)

end HodgeAtoms
