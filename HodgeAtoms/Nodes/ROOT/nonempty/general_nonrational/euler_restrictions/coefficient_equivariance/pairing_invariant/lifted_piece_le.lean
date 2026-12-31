module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_piece_ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structure
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.pairing_invariant.piece_map_le_of_symm

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Lifting the coefficients of total rational Betti cohomology carries each piece of the
componentwise Hodge structure into the corresponding piece of the smooth projective
realization. -/
@[blueprint "betti_piece_map_le_lifted_realization"]
theorem bettiPiece_map_le_liftedRealization
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let T := TopCat.of (ComplexPoint Y)
    let H : Type := ⨁ k : ℕ, (Cohomology ℚ T k : Type)
    let HQ : ℕ → Type := fun k =>
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T) : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y).1
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let e : H ≃ₗ[ℚ] DirectSum ℕ HQ := DirectSum.congrLinearEquiv fun k =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).symm.toLinearEquiv
    let D' := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
    ∀ pq : ℤ × ℤ,
      ((TwistInvariance.smoothProjectiveBettiHodgeStructure Y).piece pq).map
        (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) e).toLinearMap ≤ D'.piece pq := by
  intro T H HQ e D' pq
  let _ : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y).1
  let _ : FiniteDimensional ℚ (DirectSum ℕ HQ) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  refine rationalHodgePiece_map_le_of_symm e
    (TwistInvariance.smoothProjectiveBettiHodgeStructure Y) D' (fun pq => ?_) pq
  let HQ' : ℕ → Type := fun k =>
    (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)
  let eQ : DirectSum ℕ HQ ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
    (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
  let comp : H ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
    (cochainModelComparison ℚ T k).toLinearEquiv
  have happ {N P : ℕ → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℚ (N i)]
      [∀ i, AddCommGroup (P i)] [∀ i, Module ℚ (P i)] (u : ∀ i, N i ≃ₗ[ℚ] P i) (i : ℕ)
      (x : N i) : DirectSum.congrLinearEquiv u (DirectSum.lof ℚ ℕ N i x) =
        DirectSum.lof ℚ ℕ P i (u i x) :=
    DirectSum.lmap_lof (fun j => (u j).toLinearMap) i x
  let u1 : ∀ k, (Cohomology ℚ T k : Type) ≃ₗ[ℚ] HQ k := fun k =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
      (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).symm.toLinearEquiv
  let u2 : ∀ k, HQ k ≃ₗ[ℚ] HQ' k := fun k =>
    (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
  let u3 : ∀ k, (Cohomology ℚ T k : Type) ≃ₗ[ℚ] HQ' k := fun k =>
    (cochainModelComparison ℚ T k).toLinearEquiv
  have hk (k : ℕ) (b : (Cohomology ℚ T k : Type)) : u2 k (u1 k b) = u3 k b := by
    simp only [u3, cochainModelComparison_eq_homologyMapIso]
    exact (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.apply_symm_apply _
  have hcomp (a : H) : eQ (e a) = comp a := by
    have h : eQ.toLinearMap ∘ₗ e.toLinearMap = comp.toLinearMap := by
      refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun b => ?_
      have h1 : e (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ T j : Type)) k b) =
          DirectSum.lof ℚ ℕ HQ k (u1 k b) :=
        DirectSum.lmap_lof (fun j => (u1 j).toLinearMap) k b
      have h2 : eQ (DirectSum.lof ℚ ℕ HQ k (u1 k b)) =
          DirectSum.lof ℚ ℕ HQ' k (u2 k (u1 k b)) :=
        DirectSum.lmap_lof (fun j => (u2 j).toLinearMap) k (u1 k b)
      have h3 : comp (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ T j : Type)) k b) =
          DirectSum.lof ℚ ℕ HQ' k (u3 k b) :=
        DirectSum.lmap_lof (fun j => (u3 j).toLinearMap) k b
      exact (congrArg eQ h1).trans (h2.trans ((congrArg (DirectSum.lof ℚ ℕ HQ' k) (hk k b)).trans
        h3.symm))
    exact LinearMap.congr_fun h a
  have hC (u : ℂ ⊗[ℚ] H) :
      LinearEquiv.baseChange ℚ ℂ _ _ eQ (LinearEquiv.baseChange ℚ ℂ _ _ e u) =
        LinearEquiv.baseChange ℚ ℂ _ _ comp u := by
    induction u using TensorProduct.inductionOn with
    | tmul c a => simp only [LinearEquiv.baseChange_tmul, hcomp]
    | add u v hu hv => simp only [map_add, hu, hv]
  obtain ⟨_, _, D₀, hD₀, _⟩ := poincare_pairing_hodge_circle_invariance n Y
  have hA : (D'.piece pq).map (LinearEquiv.baseChange ℚ ℂ _ _ eQ).toLinearMap ≤
      D₀.piece pq := by
    rw [hD₀ pq.1 pq.2]
    exact hodgePieceULiftComparison n Y pq
  have hB : D₀.piece pq =
      ((TwistInvariance.smoothProjectiveBettiHodgeStructure Y).piece pq).map
        (LinearEquiv.baseChange ℚ ℂ _ _ comp).toLinearMap := by
    rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece,
      (TwistInvariance.componentwiseBettiHodgeFacts Y).2.2.2.2 pq]
    exact (hD₀ pq.1 pq.2).trans
      (canonicalRationalHodgeStructure_piece_map_eq n Y pq.1 pq.2).symm
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hA (Submodule.mem_map_of_mem hx)
  rw [hB] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  have hxe : LinearEquiv.baseChange ℚ ℂ _ _ e y = x :=
    (LinearEquiv.baseChange ℚ ℂ _ _ eQ).injective ((hC y).trans hxy)
  rw [← hxe, LinearEquiv.baseChange_symm]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact hy

end HodgeAtoms
