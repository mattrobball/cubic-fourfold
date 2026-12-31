module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The composite in the rational-to-complex comparison sends a homogeneous rational class to a
class supported in the same cohomological degree. -/
theorem smoothComparison_apply_tmul_of
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (i : Fin (L + 1)) (q : ℕ) (hq : q ≠ deg i) :
    (complexPointULiftToBetti Y.over
      ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
        ((1 : ℂ) ⊗ₜ[ℚ]
          (DirectSum.congrLinearEquiv fun k : ℕ =>
            let rawToTauCeti :=
              (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
                (bettiHcCochainIso ℚ (TopCat.of Y.analyticPoint)).symm
            rawToTauCeti.toLinearEquiv.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
          (φ i)))) q = 0 := by
  classical
  obtain ⟨a, ha⟩ := hφ i
  let HQ := fun k : ℕ =>
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
        (Opposite.op (TopCat.of (ComplexPoint Y.over))))
  let HC := fun k : ℕ =>
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj
        (Opposite.op (TopCat.of (ComplexPoint Y.over))))
  letI : ∀ k, Module ℚ (HC k) := fun k => Module.compHom (HC k) (algebraMap ℚ ℂ)
  let F : ∀ k : ℕ, Singular.Cohomology ℚ (TopCat.of Y.analyticPoint) k ≃ₗ[ℚ] HQ k := fun k =>
    let rawToTauCeti :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (bettiHcCochainIso ℚ (TopCat.of Y.analyticPoint)).symm
    rawToTauCeti.toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
  change (complexPointULiftToBetti Y.over
    ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
      ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.congrLinearEquiv F) (φ i)))) q = 0
  rw [ha]
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
  have hcomp := (smoothProjectiveTotalBettiCoefficientComparison Y.over).2 (1 : ℂ)
    (DirectSum.of HQ (deg i) (F (deg i) a))
  refine (congrArg (fun z => (complexPointULiftToBetti Y.over z) q) hcomp).trans ?_
  rw [one_smul, DirectSum.lmap_of, complexPointULiftToBetti_of]
  exact DirectSum.of_eq_of_ne (deg i) q _ hq

set_option backward.isDefEq.respectTransparency false in
/-- A basis vector of the complex Poincaré basis coming from a rational basis vector of degree `d`
is supported in cohomological degree `d`. -/
theorem quantumPoincareBasis_fst_degree_zero
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (i : Fin (L + 1)) (q : ℕ) (hq : q ≠ deg i) :
    ((quantumPoincareBasis Y φ).1 i) q = 0 := by
  rw [quantumPoincareBasis_fst_apply]
  exact smoothComparison_apply_tmul_of Y φ deg hφ i q hq

end HodgeAtoms
