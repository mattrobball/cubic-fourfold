module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.trilinear_circle_invariance.cup_product_circle_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.baseChangeCircleInvarianceOfPieceMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_direct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_piece_ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open AlgebraicTopology.Singular
open scoped BigOperators CategoryTheory MonObj TensorProduct

namespace HodgeAtoms

/-- The cup-trace trilinear form is invariant under the Hodge circle action. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.cup_pairing_invariance.trilinear_circle_invariance"]
theorem trilinear_circle_invariance
    (n : ℕ) (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension n Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
    let X := TopCat.of (ComplexPoint Y)
    let HQ : ℕ → Type := fun k =>
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op X) : Type)
    let H := DirectSum ℕ HQ
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let D := Classical.choose (smoothProjectiveRealization Y (by infer_instance)).2.2
    let G := Subobject.underlying.obj (Offline.hodgeGroup H D).1
    let ρ := hodgeGroupComplexPointActionHom H D
    let P := (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ))
    let V := ℂ ⊗[ℚ] H
    let HQ' : ℕ → Type := fun k =>
      (X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)
    let eQ : H ≃ₗ[ℚ] DirectSum ℕ HQ' := DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eHC : ∀ k : ℕ, X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) k ≃ₗ[ℚ] Cohomology ℚ X k := fun k =>
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) X)).toLinearEquiv
    let fundamentalZ := Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class n Y))
    let fundamentalQ :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * n) fundamentalZ
    let traceTop :=
      ((Module.Dual.eval ℚ (Homology ℚ X (2 * n)) fundamentalQ).comp
        (cohomologyEquivDualHomology ℚ X (2 * n)).toLinearMap).comp (eHC (2 * n)).toLinearMap
    let traceQ : H →ₗ[ℚ] ℚ :=
      traceTop.comp ((DirectSum.component ℚ ℕ _ (2 * n)).comp eQ.toLinearMap)
    let cupQ : LinearMap.BilinMap ℚ H H :=
      ((LinearMap.mul ℚ _).compr₂ eQ.symm.toLinearMap).compl₁₂ eQ.toLinearMap eQ.toLinearMap
    let BQ : LinearMap.BilinForm ℚ H := cupQ.compr₂ traceQ
    let cup : V →ₗ[ℂ] V →ₗ[ℂ] V := LinearMap.BilinMap.baseChange ℂ cupQ
    let B : LinearMap.BilinForm ℂ V := LinearMap.BilinForm.baseChange ℂ BQ
    let TQ : H → H → H → ℚ := fun x y z => BQ (cupQ x y) z
    let T : V → V → V → ℂ := fun x y z => B (cup x y) z
    ∀ (s : Circle) x y z,
      T (D.complexWeightAction s x) (D.complexWeightAction s y)
        (D.complexWeightAction s z) = T x y z := by
  intro X HQ H D G ρ P V HQ' eQ eHC fundamentalZ fundamentalQ traceTop traceQ cupQ BQ cup B TQ T
  let _ : AlgebraicGeometry.Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  have hCup (s : Circle) (x y : V) :
      D.complexWeightAction s (cup x y) =
        cup (D.complexWeightAction s x) (D.complexWeightAction s y) :=
    cupProductCircleEquivariance n Y s x y
  have hPair (s : Circle) (x y : V) :
      B (D.complexWeightAction s x) (D.complexWeightAction s y) = B x y := by
    obtain ⟨B'Q, hB'Q, D', hD'pieces, hCircleB'⟩ :=
      poincare_pairing_hodge_circle_invariance n Y
    let _ : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    let _ : FiniteDimensional ℚ (DirectSum ℕ HQ') := Module.Finite.equiv eQ
    refine baseChangeCircleInvarianceOfPieceMap eQ D D' BQ B'Q ?_ ?_ s (hCircleB' s) x y
    · intro v w
      rw [hB'Q]
      have hint : ∀ u,
          HodgeAtoms.rationalIntegration n Y u
          = (cohomologyEquivDualHomology ℚ X (2 * n) (u (2 * n)))
            (((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (2 * n))
              (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class n Y)))) :=
        fun _ => rfl
      simp only [BQ, cupQ, traceQ, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, traceTop,
        eHC, Module.Dual.eval_apply]
      rw [hint]
      have hcompEk : ∀ y : DirectSum ℕ HQ',
          ((DirectSum.congrLinearEquiv fun k =>
            (cochainModelComparison ℚ X k).symm.toLinearEquiv) y) (2 * n)
          = (cochainModelComparison ℚ X (2 * n)).symm.toLinearEquiv (y (2 * n)) := by
        intro y
        simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, LinearEquiv.coe_coe]
      rw [hcompEk, chosenWitnessTransportDirect X (2 * n)]
      rfl
    · intro pq
      rw [hD'pieces pq.1 pq.2]
      exact hodgePieceULiftComparison n Y pq
  have hCircleT (s : Circle) (x y z : V) :
      T (D.complexWeightAction s x) (D.complexWeightAction s y)
        (D.complexWeightAction s z) = T x y z := by
    change B (cup (D.complexWeightAction s x) (D.complexWeightAction s y))
      (D.complexWeightAction s z) = B (cup x y) z
    rw [← hCup s x y]
    exact hPair s (cup x y) z
  intro s x y z
  exact hCircleT s x y z

end HodgeAtoms

end
