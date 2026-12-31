module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The rational integration of total Betti cohomology built from the
`Classical.choose (betti_hc_cochain_comparison ℚ)` transport coincides linearly with
`HodgeAtoms.rationalIntegration` precomposed with the direct sum of the degreewise
`cochainModelComparison`-symm transports. -/
@[blueprint "HodgeAtoms.rationalIntegrationOldEqNew"]
theorem rationalIntegrationOldEqNew
    (N : ℕ) (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    let X := AlgebraicGeometry.ComplexPoint Y
    let T : TopCat.{0} := TopCat.of X
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let H := DirectSum ℕ HQ
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
    let fundamentalClass : Homology ℤ T (2 * N) :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
    let fundamentalClass_Q : Homology ℚ T (2 * N) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N)
        fundamentalClass
    let rationalTrace : HQ (2 * N) →ₗ[ℚ] ℚ :=
      { toFun := fun γ =>
          (cohomologyEquivDualHomology ℚ T (2 * N) (e_Q (2 * N) γ)) fundamentalClass_Q
        map_add' := by intro a b; simp
        map_smul' := by intro c a; simp }
    let rationalIntegration : H →ₗ[ℚ] ℚ :=
      rationalTrace.comp (DirectSum.component ℚ ℕ HQ (2 * N))
    let e_Q' : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      (HodgeAtoms.cochainModelComparison ℚ T j).symm.toLinearEquiv
    (HodgeAtoms.rationalIntegration N Y).comp
        (DirectSum.congrLinearEquiv e_Q').toLinearMap = rationalIntegration := by
  intro X T HQ H e_Q fundamentalClass fundamentalClass_Q rationalTrace rationalIntegration e_Q'
  have hQint : ∀ n (γ : HQ n),
      rationalIntegration (DirectSum.of HQ n γ)
      = if h : n = 2 * N then rationalTrace (h ▸ γ) else 0 := by
    intro n γ
    show rationalTrace ((DirectSum.of HQ n γ) (2 * N)) = _
    by_cases h : n = 2 * N
    · subst h
      simp [DirectSum.of_eq_same]
    · simp [h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
  have hintN : ∀ v,
      HodgeAtoms.rationalIntegration N Y v
      = cohomologyEquivDualHomology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N)
          (v (2 * N))
          (((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
              (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N))
            (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y)))) := fun _ => rfl
  apply LinearMap.ext
  intro φ
  induction φ using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of m γ =>
    rw [LinearMap.comp_apply, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_of]
    by_cases hm : m = 2 * N
    · subst hm
      rw [hintN, hQint (2 * N) γ]
      rw [dif_pos rfl]
      simp only [DirectSum.of_eq_same]
      have h1 : rationalTrace γ =
          ((cohomologyEquivDualHomology ℚ T (2 * N))
            ((((Iso.refl _).trans
                ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
                  (2 * N)).mapIso (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv)
              γ))
          (((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N))
            (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y)))) := rfl
      rw [h1]
      have h2 := chosenWitnessTransportEq T (2 * N) γ
      rw [h2]
      rfl
    · rw [hQint m γ]
      rw [hintN]
      simp only [hm]
      simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)]

end HodgeAtoms
