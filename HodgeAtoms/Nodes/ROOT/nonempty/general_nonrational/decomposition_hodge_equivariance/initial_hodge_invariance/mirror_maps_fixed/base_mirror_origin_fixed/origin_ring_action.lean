module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_algebraic_chern_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complexification
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_hodge_ring_action

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- A linear automorphism preserving cup product and unit is an algebra automorphism. -/
theorem baseCohomologyActionAlgEquiv (Y : SmoothProjectiveComplexVariety) :
    let TC := TopCat.of (ComplexPoint Y.over)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let compareZ : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] HC :=
      (eulerBettiComparison Y).trans (complexBettiToTauCeti TC)
    let cupDeg (p q : ℕ) :
        Cohomology ℚ TC p →ₗ[ℚ] Cohomology ℚ TC q →ₗ[ℚ] Cohomology ℚ TC (p + q) :=
      { toFun := fun a =>
          { toFun := fun b => rationalCohomologyCupOnHC TC p q a b
            map_add' := fun b₁ b₂ => (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
              simp [rationalCohomologyTauCetiEquiv_cup]
            map_smul' := fun c b => (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
              simp [rationalCohomologyTauCetiEquiv_cup] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b =>
          (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup]
        map_smul' := fun c a => LinearMap.ext fun b =>
          (rationalCohomologyTauCetiEquiv TC (p + q)).injective <| by
            simp [rationalCohomologyTauCetiEquiv_cup] }
    let cupZ : LinearMap.BilinMap ℚ VC VC :=
      DirectSum.toModule ℚ ℕ (VC →ₗ[ℚ] VC) fun p =>
        LinearMap.flip (DirectSum.toModule ℚ ℕ (Cohomology ℚ TC p →ₗ[ℚ] VC) fun q =>
          LinearMap.flip ((cupDeg p q).compr₂
            (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) (p + q))))
    let cupC := LinearMap.BilinMap.baseChange ℂ cupZ
    let u0 : Cohomology ℚ TC 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ TC).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) TC))
    let unit : VC := DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) 0 u0
    ∀ gZC : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VC),
      (∀ x y, gZC (cupC x y) = cupC (gZC x) (gZC y)) →
      gZC ((1 : ℂ) ⊗ₜ[ℚ] unit) = (1 : ℂ) ⊗ₜ[ℚ] unit →
      ∃ σ : HC ≃ₐ[ℂ] HC, ∀ v, σ (compareZ v) = compareZ (gZC v) := by
  intro TC VC HC compareZ cupDeg cupZ cupC u0 unit gZC hcup hunit
  have hcompare_one : ∀ a : VC,
      compareZ ((1 : ℂ) ⊗ₜ[ℚ] a) =
        DirectSum.map (rationalToComplexCohomology TC)
          (DirectSum.map (fun m => (rationalCohomologyTauCetiEquiv TC m).toAddMonoidHom) a) :=
    compareZ_one_tmul Y
  -- Cup product compatibility of `compareZ`.
  have hcompare_mul : ∀ x y : ℂ ⊗[ℚ] VC, compareZ (cupC x y) = compareZ x * compareZ y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply, add_mul, hx₁, hx₂]
    | tmul c₁ a =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, mul_add, hy₁, hy₂]
      | tmul c₂ b =>
        have h1 : c₁ ⊗ₜ[ℚ] a = c₁ • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : c₂ ⊗ₜ[ℚ] b = c₂ • ((1 : ℂ) ⊗ₜ[ℚ] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, h2]
        simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
        congr 2
        have hcupC_one : cupC ((1 : ℂ) ⊗ₜ[ℚ] a) ((1 : ℂ) ⊗ₜ[ℚ] b) =
            (1 : ℂ) ⊗ₜ[ℚ] (cupZ a b) := by
          simp [cupC, LinearMap.BilinMap.baseChange_tmul]
        rw [hcupC_one, hcompare_one, hcompare_one, hcompare_one,
          ← rationalToComplexMap_mul (ComplexPoint Y.over)]
        congr 1
        refine DirectSum.induction_on a ?_ ?_ ?_
        · simp only [map_zero, LinearMap.zero_apply, zero_mul]
        · intro p α
          refine DirectSum.induction_on b ?_ ?_ ?_
          · simp only [map_zero, mul_zero]
          · intro q β
            rw [← DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of ℚ]
            have hcup_lof : cupZ (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) p α)
                (DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) q β) =
                DirectSum.lof ℚ ℕ (fun k => Cohomology ℚ TC k) (p + q)
                  (rationalCohomologyCupOnHC TC p q α β) := by
              dsimp only [cupZ]
              rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof,
                LinearMap.flip_apply]
              rfl
            rw [hcup_lof, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
              DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]
            change DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
              (p + q) (rationalCohomologyTauCetiEquiv TC (p + q)
                (rationalCohomologyCupOnHC TC p q α β)) =
              DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
                p (rationalCohomologyTauCetiEquiv TC p α) *
                DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
                  q (rationalCohomologyTauCetiEquiv TC q β)
            rw [rationalCohomologyTauCetiEquiv_cup,
              (singularCohomologyCupAlgebra TC ℚ).1 p q _ _]
          · intro b₁ b₂ hb₁ hb₂
            simp only [map_add, mul_add, hb₁, hb₂]
        · intro a₁ a₂ ha₁ ha₂
          simp only [map_add, LinearMap.add_apply, add_mul, ha₁, ha₂]
  -- Unit compatibility of `compareZ`.
  have hcompare_one_unit : compareZ ((1 : ℂ) ⊗ₜ[ℚ] unit) = 1 := by
    rw [hcompare_one]
    have hQ : DirectSum.map (fun m => (rationalCohomologyTauCetiEquiv TC m).toAddMonoidHom) unit =
        (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) := by
      change DirectSum.map _ (DirectSum.of (fun k => Cohomology ℚ TC k) 0 u0) = _
      rw [DirectSum.map_of]
      have hu0 : rationalCohomologyTauCetiEquiv TC 0 u0 =
          TopCat.singularCohomologyZeroOne (k := ℚ) TC := by
        have hc := cochainModelComparison_eq_homologyMapIso ℚ TC 0
        change (cochainModelComparison ℚ TC 0).toLinearEquiv u0 = _
        rw [hc]
        exact LinearEquiv.apply_symm_apply _ _
      change DirectSum.of (fun k => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k))
        0 (rationalCohomologyTauCetiEquiv TC 0 u0) = _
      rw [hu0]
      exact ((DirectSum.one_def
        (fun n => ↥(TC.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n))).trans
        (congrArg _ (singularCohomology_gOne_eq _ ℚ))).symm
    rw [hQ]
    exact rationalToComplexMap_one (ComplexPoint Y.over)
  -- Upgrade `compareZ ∘ gZ ∘ compareZ⁻¹` to a ℂ-algebra equivalence `σ : HC ≃ₐ[ℂ] HC`.
  let σ_lin : HC ≃ₗ[ℂ] HC := compareZ.symm.trans (gZC.trans compareZ)
  have hunit_fix : gZC ((1 : ℂ) ⊗ₜ[ℚ] unit) = (1 : ℂ) ⊗ₜ[ℚ] unit := hunit
  have hcup_pres : ∀ a b : ℂ ⊗[ℚ] VC, gZC (cupC a b) = cupC (gZC a) (gZC b) := hcup
  have hσ_one : σ_lin 1 = 1 := by
    have h1 : compareZ.symm 1 = (1 : ℂ) ⊗ₜ[ℚ] unit := by
      rw [← hcompare_one_unit, LinearEquiv.symm_apply_apply]
    change compareZ (gZC (compareZ.symm 1)) = 1
    rw [h1, hunit_fix, hcompare_one_unit]
  have hσ_mul : ∀ x y : HC, σ_lin (x * y) = σ_lin x * σ_lin y := fun x y => by
    change compareZ (gZC (compareZ.symm (x * y))) =
      compareZ (gZC (compareZ.symm x)) * compareZ (gZC (compareZ.symm y))
    have hxy : compareZ.symm (x * y) = cupC (compareZ.symm x) (compareZ.symm y) := by
      apply compareZ.injective
      rw [LinearEquiv.apply_symm_apply, hcompare_mul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [hxy, hcup_pres, hcompare_mul]
  let σ : HC ≃ₐ[ℂ] HC :=
    { toFun := σ_lin
      invFun := σ_lin.symm
      left_inv := σ_lin.left_inv
      right_inv := σ_lin.right_inv
      map_mul' := hσ_mul
      map_add' := σ_lin.map_add
      map_smul' := σ_lin.map_smul }
  refine ⟨σ, fun v => ?_⟩
  change compareZ (gZC (compareZ.symm (compareZ v))) = _
  rw [LinearEquiv.symm_apply_apply]

end HodgeAtoms
