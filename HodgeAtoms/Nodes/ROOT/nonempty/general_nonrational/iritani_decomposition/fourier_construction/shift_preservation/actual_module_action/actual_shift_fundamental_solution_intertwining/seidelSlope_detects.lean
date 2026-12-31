module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

import Mathlib.Algebra.MvPolynomial.Funext

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "LocH(" V ")" => (HomogeneousParameterLocalization ℂ) ⊗[ℚ] OrdinaryCohomologyRing (An(V)) ℚ

local notation "Index" => {a : ℕ // 0 < a}

/-- A polynomial represents a localized two-variable value if clearing an invertible polynomial denominator gives the same scalar evaluations at every integer pair away from the zero locus of a fixed nonzero polynomial. -/
theorem seidelSlope_detects (p : MvPolynomial Bool ℂ) (y : HomogeneousParameterLocalization ℂ)
    (den num exc : MvPolynomial Bool ℂ) (he : exc ≠ 0)
    (hd : IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) den))
    (hy : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) den * y =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) num)
    (h : ∀ a b : ℤ, let ev := MvPolynomial.eval (fun i : Bool => if i then (a : ℂ) else (b : ℂ))
      ev exc ≠ 0 → ev den * ev p = ev num) :
    algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p = y := by
  have hgrid : exc * (den * p) = exc * num := by
    refine MvPolynomial.funext_set (fun _ : Bool => Set.range fun n : ℤ => (n : ℂ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) ?_
    intro x hx
    obtain ⟨a, ha⟩ := hx true (Set.mem_univ _)
    obtain ⟨b, hb⟩ := hx false (Set.mem_univ _)
    have hpair : x = fun i : Bool => if i then (a : ℂ) else (b : ℂ) := by
      funext i
      cases i
      · exact hb.symm
      · exact ha.symm
    have hh : MvPolynomial.eval x exc ≠ 0 →
        MvPolynomial.eval x den * MvPolynomial.eval x p = MvPolynomial.eval x num := by
      rw [hpair]
      exact h a b
    rw [map_mul, map_mul, map_mul]
    by_cases hz : MvPolynomial.eval x exc = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [hh hz]
  apply hd.mul_right_inj.mp
  rw [hy, ← map_mul, mul_left_cancel₀ he hgrid]

end HodgeAtoms
