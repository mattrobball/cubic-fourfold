module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import Mathlib.Algebra.Module.LinearMap.Rat

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- On an unlifted rational cohomology class, rational-to-complex change of coefficients is
the degreewise composite of the rational ULift comparison, the coefficient change, and the
complex ULift comparison. -/
theorem rationalToComplexCohomology_eq_bulkFactor
    (Y : SmoothProjectiveComplexVariety) (r : ℕ)
    (x : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r) :
    rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r x =
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).hom.hom
        (((rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y.over))).1.2.1 r).hom
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).inv.hom x)) := by
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  rw [rationalToComplexCohomology_apply T r,
    (rationalToComplexBettiCoefficients T).2.2.1 r]
  simp only [actualComplexPointSingularCohomologyULiftIso_eq_mapIso]
  rfl

/-- The degreewise rational-to-complex comparison map on the total rational cohomology of
the complex points of a smooth projective complex variety. -/
noncomputable def eulerBettiRationalPhi (Y : SmoothProjectiveComplexVariety) :
    (⨁ r : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)) →+
      (⨁ r : ℕ,
        ((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r : Type)) :=
  DirectSum.map (fun r =>
    (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r).comp
      ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) r).hom.hom.toAddMonoidHom))

/-- The degree-`r` value of `eulerBettiRationalPhi`. -/
theorem eulerBettiRationalPhi_apply (Y : SmoothProjectiveComplexVariety) (r : ℕ)
    (w : ⨁ r : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)) :
    eulerBettiRationalPhi Y w r =
      rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) r
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) r).hom (w r)) := by
  rw [eulerBettiRationalPhi, DirectSum.map_apply]
  rfl

/-- The Euler-Betti comparison followed by the complex Betti-to-TauCeti comparison sends a
pure rational tensor `1 ⊗ w` to the degreewise rational-to-complex comparison of `w`. -/
theorem complexBettiToTauCeti_eulerBettiComparison_one_tmul_phi
    (Y : SmoothProjectiveComplexVariety)
    (w : ⨁ r : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)) :
    complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
        (eulerBettiComparison Y ((1 : ℂ) ⊗ₜ[ℚ] w)) =
      eulerBettiRationalPhi Y w := by
  have h1 := complexBettiToTauCeti_eulerBettiComparison_one_tmul Y
    (fun _ : PUnit => w) PUnit.unit
  rw [h1, bulkCorrelatorInsertion_eq_def]
  refine DFinsupp.ext fun r => ?_
  rw [DirectSum.map_apply]
  exact (rationalToComplexCohomology_eq_bulkFactor Y r
    ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) r).hom (w r))).symm

/-- On a tensor `c ⊗ w` with complex scalar `c`, the Euler-Betti-then-TauCeti comparison is
`c` times the degreewise rational-to-complex comparison of `w`. -/
theorem complexBettiToTauCeti_eulerBettiComparison_tmul
    (Y : SmoothProjectiveComplexVariety) (c : ℂ)
    (w : ⨁ r : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)) :
    complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
        (eulerBettiComparison Y (c ⊗ₜ[ℚ] w)) =
      c • eulerBettiRationalPhi Y w := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul,
    complexBettiToTauCeti_eulerBettiComparison_one_tmul_phi]

/-- Naturality of `complexBettiToTauCeti ∘ eulerBettiComparison` under base change of rational
pullback along a continuous map between complex points of smooth projective complex varieties. -/
theorem complexBettiToTauCeti_eulerBettiComparison_baseChange_naturality
    (Y₁ Y₂ : SmoothProjectiveComplexVariety)
    (f : TopCat.of (ComplexPoint Y₂.over) ⟶ TopCat.of (ComplexPoint Y₁.over))
    (u : ℂ ⊗[ℚ] ⨁ r : ℕ,
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y₁.over)) r : Type)) :
    complexBettiToTauCeti (TopCat.of (ComplexPoint Y₂.over))
        (eulerBettiComparison Y₂
          ((DirectSum.lmap (fun r => cohomologyMap ℚ r f)).baseChange ℂ u)) =
      DirectSum.lmap (fun r =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) f r).hom)
        (complexBettiToTauCeti (TopCat.of (ComplexPoint Y₁.over))
          (eulerBettiComparison Y₁ u)) := by
  induction u using TensorProduct.inductionOn with
  | tmul c w =>
      rw [LinearMap.baseChange_tmul]
      have hphi : eulerBettiRationalPhi Y₂
            ((DirectSum.lmap (fun r => cohomologyMap ℚ r f)) w) =
          DirectSum.lmap (fun r =>
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) f r).hom)
            (eulerBettiRationalPhi Y₁ w) := by
        refine DFinsupp.ext fun r => ?_
        rw [eulerBettiRationalPhi_apply, DirectSum.lmap_apply, DirectSum.lmap_apply,
          eulerBettiRationalPhi_apply]
        change rationalToComplexCohomology (TopCat.of (ComplexPoint Y₂.over)) r
            ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y₂.over)) r).hom
              (cohomologyMap ℚ r f (w r))) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) f r).hom
            (rationalToComplexCohomology (TopCat.of (ComplexPoint Y₁.over)) r
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y₁.over)) r).hom (w r)))
        rw [rationalCochainModelComparison_naturality r f (w r)]
        exact (rationalToComplexCohomology_naturality f r
          ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y₁.over)) r).hom (w r))).symm
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul,
        complexBettiToTauCeti_eulerBettiComparison_one_tmul_phi,
        complexBettiToTauCeti_eulerBettiComparison_tmul, map_smul, hphi]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

end HodgeAtoms
