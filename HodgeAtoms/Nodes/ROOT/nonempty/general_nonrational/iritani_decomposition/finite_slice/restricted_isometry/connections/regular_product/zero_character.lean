module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.connection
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
attribute [local irreducible] degreewiseBulkCoordinateCompletion admissibleSubstitution quantumPoincareBasis

/-- Vanishing of the constant vector makes the character trivial and removes the subtraction. -/
theorem finiteSlice_zero_character
    {K V L J D : Type} [Fintype K] [DecidableEq K] [AddCommGroup V] [Module ℂ V]
    [Zero L] [DecidableEq L] [Zero J] [DecidableEq J]
    (bas : Module.Basis K ℂ V) (deg : K → ℕ) (a : K → L → J → ℂ)
    (unit : K) (pair : K → D → ℂ)
    (hz : ∑ i, a i 0 0 • bas i = 0) :
    (∀ d : D, Complex.exp (∑ i : {i : K // i ≠ unit ∧ (deg i : ℤ) = 2},
        pair i.1 d * a i.1 0 0) = 1) ∧
    ∀ l m, (∑ i, (a i l m - if deg i = 2 ∧ l = 0 ∧ m = 0 then a i 0 0 else 0) • bas i) =
      ∑ i, a i l m • bas i := by
  have ha : ∀ i, a i 0 0 = 0 := by
    intro i
    have h := congrFun (bas.repr_sum_self (fun j => a j 0 0)) i
    rw [hz] at h
    simp only [map_zero, Finsupp.zero_apply] at h
    exact h.symm
  refine ⟨fun d => ?_, fun l m => ?_⟩
  · simp [ha]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : deg i = 2 ∧ l = 0 ∧ m = 0
    · rw [ite_eq_left hc, ha i, sub_zero]
    · rw [ite_eq_right hc, sub_zero]

end
end HodgeAtoms
