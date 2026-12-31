module
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.target_connections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.curve_weight_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.twisted_connection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.operator_values.api
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

theorem finiteSlice_regular_leibniz
    (R : AlgCat.{0} ℂ) (db : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing grading]
    [SupercommutativeAlgebra R grading]
    (𝒜 : ZMod 2 → Submodule ℂ R) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal R)
    {Y : SmoothProjectiveComplexVariety}
    {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    (cur : Multiplicative (effectiveNumericalCurveClasses Y.structureMap) → R)
    (u₀ : Fin (L + 1) → R)
    (star : (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]) →+ (R ⊗[ℂ] Hℂ[Y]))
    (hs : finiteSliceRegularProduct R grading 𝒜 F Y φ deg hφ cur u₀ star)
    {M : Type} [AddCommMonoid M] [TopologicalSpace R]
    {z a : R} {Q : M → R} {b : {k : ℕ // 0 < k} → R}
    (ops : LaurentConeBulkOperators R M db z a Q b)
    (hp : ∀ i x, x ∈ 𝒜 i → ops.parity x = (-1 : ℤ) ^ i.val • x)
    {Ξ : Type} (κ : Ξ → Hℂ[Y]) (χ : Ξ → M →+ ℂ) (w : Ξ → ℂ)
    (hκ : ∀ ξ i, (quantumPoincareBasis Y φ).1.repr (κ ξ) i ≠ 0 → deg i = 2) :
    let bas := (quantumPoincareBasis Y φ).1
    let e := TensorProduct.comm ℂ Hℂ[Y] R
    let pull := parameterPullbackOperators R db ops (⇑bas) u₀ star κ χ w
    let up (δ : R →ₗ[ℂ] R) (y : Hℂ[Y]) (x : R ⊗[ℂ] Hℂ[Y]) :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Hℂ[Y] x +
        star ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Hℂ[Y] (∑ i, u₀ i ⊗ₜ[ℂ] bas i)) x
    let rule (δ : R →ₗ[ℂ] R) (y : Hℂ[Y]) (P : R → R)
        (T : Hℂ[Y] ⊗[ℂ] R → Hℂ[Y] ⊗[ℂ] R) :=
      (∀ x x', up δ y (x + x') = up δ y x + up δ y x') ∧
      (∀ c x, up δ y (c • x) = (z * δ c) • x + P c • up δ y x) ∧
      ∀ x, e.symm (up δ y x) = T (e.symm x)
    (∀ k, rule (ops.bulkDerivative k) 0 (fun c => if Odd (db k) then ops.parity c else c)
      (pull.1 k)) ∧
    ∀ ξ, rule (ops.curveDerivation (χ ξ) (w ξ)) (κ ξ) id (pull.2 ξ) := by
  intro bas e pull up rule
  obtain ⟨U, dU, BA, h, v, u', expV, ev, pair, red, hf, _, _⟩ :=
    (finiteSliceRegularProduct_iff ..).mp hs
  let := dU
  letI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis bas
  have laws := parameterPullbackOperators_twisted_leibniz R hf db ops hp κ χ w (by
    intro ξ i hi
    rw [hκ ξ i hi]
    decide)
  have aux (δ : R →ₗ[ℂ] R) (y : Hℂ[Y]) (P : R → R)
      (T : Hℂ[Y] ⊗[ℂ] R → Hℂ[Y] ⊗[ℂ] R)
      (ht : ∃ T' : (Hℂ[Y] ⊗[ℂ] R) →+ (Hℂ[Y] ⊗[ℂ] R), (∀ x, T' x = T x) ∧
        ∀ c x, e (T' (e.symm (c • e x))) = (z * δ c) • e x + P c • e (T' x))
      (he : ∀ x, e (T (e.symm x)) = up δ y x) : rule δ y P T := by
    obtain ⟨T', eq, law⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · intro x x'
      simp only [up, map_add]
      abel
    · intro c x
      have h := law c (e.symm x)
      simp only [eq, e.apply_symm_apply, he] at h
      exact h
    · intro x
      rw [← he, e.symm_apply_apply]
  constructor
  · intro k
    refine aux _ _ _ _ (laws.1 k) ?_
    intro x
    simp only [pull, parameterPullbackOperators_bulk_apply, e, up, map_add,
      ← LinearMap.rTensor_comm, map_zero, LinearEquiv.apply_symm_apply, TensorProduct.tmul_zero,
      zero_add, map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul]
  · intro ξ
    refine aux _ _ _ _ (laws.2 ξ) ?_
    intro x
    simp only [pull, parameterPullbackOperators_curve_apply, e, up, map_add,
      ← LinearMap.rTensor_comm, map_zero, LinearEquiv.apply_symm_apply, map_sum,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul]

end
end HodgeAtoms
