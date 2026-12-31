module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.LinearAlgebra.SpecialLinearGroup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.form_invariant_of_piece_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_matrix_correlator_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.scalar_extension_basis_value
import TauCeti.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Every complex point of the Hodge group of total rational cohomology preserves each numerical
genus-zero primary correlator. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant"]
theorem eulerBetti_correlator_invariant (Y : SmoothProjectiveComplexVariety) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    ∀ g (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
      (v : Fin n → ⨁ r : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r),
      numericalPrimaryCorrelator Y n d (fun i => complexBettiToTauCeti _
          (((E.symm.trans (hodgeGroupComplexPointActionHom H D g)).trans E) (v i))) =
        numericalPrimaryCorrelator Y n d (fun i => complexBettiToTauCeti _ (v i)) := by
  intro H D E g n d v
  classical
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  by_cases hs : Subsingleton H
  · have : Subsingleton (⨁ r : ℕ,
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) := E.symm.toEquiv.subsingleton
    exact congrArg _ (funext fun i => congrArg _ (Subsingleton.elim _ _))
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
  -- a homogeneous rational basis
  let b0 := DFinsupp.basis fun r : ℕ =>
    Module.Free.chooseBasis ℚ (Singular.Cohomology ℚ T r)
  have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hs
  have : Finite (Σ r : ℕ, Module.Free.ChooseBasisIndex ℚ (Singular.Cohomology ℚ T r)) :=
    Module.Finite.finite_basis (R := ℚ) (M := H) b0
  have : Nonempty (Σ r : ℕ, Module.Free.ChooseBasisIndex ℚ (Singular.Cohomology ℚ T r)) :=
    Module.Basis.index_nonempty (R := ℚ) (M := H) b0
  obtain ⟨L, hL⟩ : ∃ L, Nat.card
      (Σ r : ℕ, Module.Free.ChooseBasisIndex ℚ (Singular.Cohomology ℚ T r)) = L + 1 :=
    Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let σ := Finite.equivFinOfCardEq hL
  let φ : Module.Basis (Fin (L + 1)) ℚ H := Module.Basis.reindex (R := ℚ) (M := H) b0 σ
  have hφ : ∀ j, ∃ a, φ j = DirectSum.of (fun r => Singular.Cohomology ℚ T r) (σ.symm j).1 a := by
    intro j
    refine ⟨Module.Free.chooseBasis ℚ (Singular.Cohomology ℚ T (σ.symm j).1) (σ.symm j).2, ?_⟩
    exact (Module.Basis.reindex_apply _ _ _).trans (DFinsupp.basis_apply _ _)
  -- the cochain model and its Hodge structure
  let HQ : ℕ → Type := fun k =>
    T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
  let comp : H ≃ₗ[ℚ] DirectSum ℕ HQ := (cochainTotalComparison T).symm
  let basis : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ HQ) := φ.map comp
  let _ : FiniteDimensional ℚ (DirectSum ℕ HQ) := Module.Finite.of_basis basis
  have hMain := hodge_invariance_of_quantum_correlators Y
  let Dc : RationalHodgeStructure (DirectSum ℕ HQ) := hMain.1.choose_spec.2.choose
  have hPieces : ∀ pq, (D.piece pq).map
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp).toLinearMap ≤ Dc.piece pq := by
    intro pq
    have hcomp : comp = DirectSum.congrLinearEquiv fun k =>
        (cochainModelComparison ℚ T k).toLinearEquiv := by
      simp only [comp, cochainTotalComparison.eq_def]
      rfl
    let N := TopologicalSpace.dim Y.over.left
    let _ : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    refine le_of_eq ?_
    rw [hcomp, TwistInvariance.smoothProjectiveBettiHodgeStructure_piece,
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).2.2.2.2 pq]
    exact (canonicalRationalHodgeStructure_piece_map_eq N Y.over pq.1 pq.2).trans
      (hMain.1.choose_spec.2.choose_spec.1 pq.1 pq.2).symm
  obtain ⟨F, hF, hCirc⟩ := hMain.2 Dc hMain.1.choose_spec.2.choose_spec.1 n d
  have hInv := rationalFormHodgeInvariant_of_pieceMap comp D Dc hPieces n F hCirc g
  have hcorr (w : Fin n → ℂ ⊗[ℚ] H) :
      numericalPrimaryCorrelator Y n d (fun i => complexBettiToTauCeti T (E (w i))) =
        formStabilizerScalarExtension F ℂ
          (fun i => LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp (w i)) := by
    have h : (numericalPrimaryCorrelator Y n d).compLinearMap
          (fun _ => (complexBettiToTauCeti T).toLinearMap ∘ₗ E.toLinearMap) =
        (formStabilizerScalarExtension F ℂ).compLinearMap
          (fun _ => (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp).toLinearMap) := by
      refine Module.Basis.ext_multilinear (fun _ => φ.baseChange ℂ) fun u => ?_
      have hL' : (fun i => ((complexBettiToTauCeti T).toLinearMap ∘ₗ E.toLinearMap)
            ((φ.baseChange ℂ) (u i))) =
          fun i => bulkCorrelatorInsertion Y (fun t => φ t) (u i) := by
        funext i
        rw [Module.Basis.baseChange_apply]
        exact complexBettiToTauCeti_eulerBettiComparison_one_tmul Y (fun t => φ t) (u i)
      have hR : (fun i => (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ) comp).toLinearMap
            ((φ.baseChange ℂ) (u i))) =
          fun i => (basis.baseChange ℂ) (u i) := by
        funext i
        simp only [basis, LinearEquiv.coe_toLinearMap, Module.Basis.baseChange_apply,
          LinearEquiv.baseChange_tmul, Module.Basis.map_apply]
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply, hL', hR,
        scalarExtension_basis_value ℂ basis n F u, hF]
      exact (hodgeMatrix_correlator_bridge Y L φ (fun j => (σ.symm j).1) hφ n d u).symm
    exact DFunLike.congr_fun h w
  have h := (hcorr _).trans ((hInv (fun i => E.symm (v i))).trans (hcorr _).symm)
  simp only [E.apply_symm_apply] at h
  exact h

end HodgeAtoms
