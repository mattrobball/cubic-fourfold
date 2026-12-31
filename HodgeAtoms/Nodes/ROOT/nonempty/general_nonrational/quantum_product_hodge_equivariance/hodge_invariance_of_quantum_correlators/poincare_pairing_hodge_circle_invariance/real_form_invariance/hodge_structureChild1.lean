module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison.betti_derham_compatibility

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti
open AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The canonical total Betti-to-de Rham map agrees with the direct sum of the canonical
singular-to-de Rham comparison after the coefficient comparison and the rational-cohomology
identification. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structure.comparison_compatibility"]
theorem hodgeStructure_comparison_compatibility
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom]
    [IsProjective Y.hom] :
    let X := ComplexPoint Y
    let T : TopCat := TopCat.of X
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let HQ_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    let HC_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let H := DirectSum ℕ HQ
    let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y).1.trans eULC)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      (cochainModelComparison ℚ T j).symm.toLinearEquiv
    let H₀ := DirectSum ℕ fun k : ℕ => Cohomology ℚ T k
    let e : H ≃ₗ[ℚ] H₀ := DirectSum.congrLinearEquiv e_Q
    let φ : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H) :=
      LinearEquiv.baseChange ℚ ℂ H₀ H e.symm
    let c := DirectSum.congrLinearEquiv (fun n => singularToDeRhamComparison Y n)
    let TDR := TwistInvariance.totalBettiToDeRham Y
    TDR.comp φ.symm.toLinearMap = c.toLinearMap.comp b.toLinearMap := by
  intro X T HQ HC HQ_ulift HC_ulift H eULQ eULC b e_Q H₀ e φ c TDR
  let V : SmoothProjectiveComplexVariety := ⟨Y.left, Y.hom⟩
  let Lr : H₀ ≃ₗ[ℚ] DirectSum ℕ HQ_ulift :=
    DirectSum.congrLinearEquiv fun k =>
      (cochainModelComparison ℚ T k).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).symm.toLinearEquiv
  let betaB := DirectSum.congrLinearEquiv fun k : ℕ =>
      (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.trans
        (singularToDeRhamComparison Y k)
  have hcompat : betaB.toLinearMap.comp
        ((Lr.baseChange ℚ ℂ _ _).trans
          (smoothProjectiveTotalBettiCoefficientComparison Y).1).toLinearMap
      = TDR := hodgeWeightSpaces_bettiDeRhamCompatibility V
  have hid1map : Lr.toLinearMap.comp e.toLinearMap = eULQ.symm.toLinearMap := by
    have hL : Lr.toLinearMap = DirectSum.lmap (fun i =>
        ((cochainModelComparison ℚ T i).toLinearEquiv.trans
          (actualComplexPointSingularCohomologyULiftIso Y ℚ i).symm.toLinearEquiv).toLinearMap) := rfl
    have he : e.toLinearMap = DirectSum.lmap (fun i => (e_Q i).toLinearMap) := rfl
    have hUL : eULQ.symm.toLinearMap = DirectSum.lmap (fun i =>
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ i).symm.toLinearEquiv).toLinearMap) := rfl
    rw [hL, he, hUL, ← DirectSum.lmap_comp]
    have hfun : (fun i => ((cochainModelComparison ℚ T i).toLinearEquiv.trans
          (actualComplexPointSingularCohomologyULiftIso Y ℚ i).symm.toLinearEquiv).toLinearMap.comp
          (e_Q i).toLinearMap) =
        (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℚ i).symm.toLinearEquiv).toLinearMap) := by
      funext i
      apply LinearMap.ext
      intro x
      show ((cochainModelComparison ℚ T i).toLinearEquiv.trans
          (actualComplexPointSingularCohomologyULiftIso Y ℚ i).symm.toLinearEquiv)
        ((cochainModelComparison ℚ T i).symm.toLinearEquiv x) =
        (actualComplexPointSingularCohomologyULiftIso Y ℚ i).symm.toLinearEquiv x
      erw [LinearEquiv.trans_apply]
      simp only [← CategoryTheory.Iso.toLinearEquiv_symm, LinearEquiv.apply_symm_apply]
      rfl
    rw [hfun]
    rfl
  have hid1 : ∀ x : H, Lr (e x) = eULQ.symm x :=
    fun x => LinearMap.congr_fun hid1map x
  have hid2map : betaB.toLinearMap = c.toLinearMap.comp eULC.toLinearMap := by
    have h1 : betaB.toLinearMap = DirectSum.lmap (fun i =>
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv.trans
          (singularToDeRhamComparison Y i)).toLinearMap) := rfl
    have h2 : c.toLinearMap = DirectSum.lmap (fun i =>
        (singularToDeRhamComparison Y i).toLinearMap) := rfl
    have h3 : eULC.toLinearMap = DirectSum.lmap (fun i =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv.toLinearMap) := rfl
    rw [h1, h2, h3, ← DirectSum.lmap_comp]
    rfl
  have hid2 : ∀ y : DirectSum ℕ HC_ulift, betaB y = c (eULC y) :=
    fun y => LinearMap.congr_fun hid2map y
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  have hφ : φ.symm (z ⊗ₜ[ℚ] x) = z ⊗ₜ[ℚ] e x := by
    rw [LinearEquiv.symm_apply_eq]
    simp only [φ, LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  have hcomp := LinearMap.congr_fun hcompat (z ⊗ₜ[ℚ] e x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, hid1, hid2] at hcomp
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hb : b (z ⊗ₜ[ℚ] x) =
      eULC ((smoothProjectiveTotalBettiCoefficientComparison Y).1 (z ⊗ₜ[ℚ] eULQ.symm x)) := by
    simp [b, LinearEquiv.baseChange_tmul]
  rw [hφ, ← hcomp]
  show c (eULC ((smoothProjectiveTotalBettiCoefficientComparison Y).1 (z ⊗ₜ[ℚ] eULQ.symm x))) =
    c (b (z ⊗ₜ[ℚ] x))
  rw [hb]

end HodgeAtoms

end
