module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal.circle_action_eq_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.form_invariant_of_piece_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.scalar_extension_basis_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The action of the Hodge group, expressed in complex cohomology through
the Betti comparison, preserves correlators with arbitrary descendant powers. -/
theorem eulerBetti_descendant_invariant (Y : SmoothProjectiveComplexVariety) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    ∀ g (n : ℕ) (k : Fin n → ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v : Fin n → ⨁ r : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r),
      complexDescendantCorrelator Y n k d (fun i => complexBettiToTauCeti _
          (((E.symm.trans (hodgeGroupComplexPointActionHom H D g)).trans E) (v i))) =
        complexDescendantCorrelator Y n k d (fun i => complexBettiToTauCeti _ (v i)) := by
  intro H D E g n k d v
  classical
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  let φ := Module.finBasis ℚ H
  let HQ : ℕ → Type := fun k =>
    T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
  let comp : H ≃ₗ[ℚ] DirectSum ℕ HQ :=
    DirectSum.congrLinearEquiv fun k => (cochainModelComparison ℚ T k).toLinearEquiv
  let basis := φ.map comp
  let _ : FiniteDimensional ℚ (DirectSum ℕ HQ) := Module.Finite.of_basis basis
  obtain ⟨Dc, hDc, F, hF, hPoint⟩ := descendantCorrelatorsHodgeInvariant Y n k d
  have hPieces : ∀ pq, (D.piece pq).map
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp).toLinearMap ≤ Dc.piece pq := by
    intro pq
    rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece,
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).2.2.2.2 pq, hDc]
  have hInv := rationalFormHodgeInvariant_of_pieceMap comp D Dc hPieces n F
    (fun z v => by
      have h := hPoint (Offline.hodgeGroupComplexCirclePointHom _ Dc z) v
      rw [hodgeGroupCirclePointActionHom_eq_complexWeightAction] at h
      exact h) g
  let change := DirectSum.map (rationalToComplexCohomology T)
  have hγ (j) : bulkCorrelatorInsertion Y (fun t => φ t) j = change (basis j) := by
    ext r
    show (bulkCorrelatorInsertion Y (fun t => φ t) j) r =
      rationalToComplexCohomology T r ((basis j) r)
    have hbasis : (basis j) r = (cochainModelComparison ℚ T r).hom ((φ j) r) := by
      simp only [basis, Module.Basis.map_apply, comp]
      rfl
    rw [hbasis, rationalToComplexCohomology_apply, bulkCorrelatorInsertion_eq_def]
    simp only [ModuleCat.hom_comp,
      actualComplexPointSingularCohomologyULiftIso_eq_mapIso, Functor.mapIso_hom,
      Functor.mapIso_inv, HomologicalComplex.homologyFunctor_map,
      (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y.over))).2.2.1]
    rfl
  have hcorr (w : Fin n → ℂ ⊗[ℚ] H) :
      complexDescendantCorrelator Y n k d (fun i => complexBettiToTauCeti T (E (w i))) =
        formStabilizerScalarExtension F ℂ
          (fun i => LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp (w i)) := by
    have h : (complexDescendantCorrelator Y n k d).compLinearMap
          (fun _ => (complexBettiToTauCeti T).toLinearMap ∘ₗ E.toLinearMap) =
        (formStabilizerScalarExtension F ℂ).compLinearMap
          (fun _ => (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp).toLinearMap) := by
      refine Module.Basis.ext_multilinear (fun _ => φ.baseChange ℂ) fun u => ?_
      have hL' : (fun i => ((complexBettiToTauCeti T).toLinearMap ∘ₗ E.toLinearMap)
            ((φ.baseChange ℂ) (u i))) =
          change ∘ (fun i => basis (u i)) := by
        funext i
        rw [Module.Basis.baseChange_apply]
        exact (complexBettiToTauCeti_eulerBettiComparison_one_tmul Y (fun t => φ t) (u i)).trans (hγ _)
      have hR : (fun i => (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp).toLinearMap
            ((φ.baseChange ℂ) (u i))) =
          fun i => (basis.baseChange ℂ) (u i) := by
        funext i
        simp only [basis, LinearEquiv.coe_toLinearMap, Module.Basis.baseChange_apply,
          LinearEquiv.baseChange_tmul, Module.Basis.map_apply]
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply, hL', hR,
        scalarExtension_basis_value ℂ basis n F u, hF]
      rw [complexDescendantCorrelator_rational]
      simp
    exact DFunLike.congr_fun h w
  have h := (hcorr _).trans ((hInv (fun i => E.symm (v i))).trans (hcorr _).symm)
  simp only [E.apply_symm_apply] at h
  exact h

end HodgeAtoms
