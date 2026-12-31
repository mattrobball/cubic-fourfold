module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- Extend a rational Betti basis to complex coefficients and take its left dual
with respect to the native Poincaré pairing. -/
@[blueprint "quantum_poincare_basis"]
noncomputable def quantumPoincareBasis
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)) :
    let X := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    Module.Basis J ℂ X × Module.Basis J ℂ X × LinearMap.BilinForm ℂ X := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let HQ := fun n => ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
  let HC := fun n => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  let compareQ (n : ℕ) : HQ n ≃ₗ[ℚ] Singular.Cohomology ℚ T n :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
  let compareC (n : ℕ) : HC n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let liftQ := DirectSum.congrLinearEquiv fun n =>
    (compareQ n).symm.trans (actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).toLinearEquiv.symm
  let unliftC := DirectSum.congrLinearEquiv fun n =>
    (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).toLinearEquiv.trans (compareC n)
  let coeffChange := (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  let e := (((φ.map liftQ).baseChange ℂ).map coeffChange).map unliftC
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let p := poincare_pairing N Y.over
  let B := p.choose
  have hB : B.Nondegenerate := ⟨p.choose_spec.2.2.2.2.1, p.choose_spec.2.2.2.2.2.1⟩
  let dual := B.dualBasis hB e
  exact (e, dual, B)

end HodgeAtoms
