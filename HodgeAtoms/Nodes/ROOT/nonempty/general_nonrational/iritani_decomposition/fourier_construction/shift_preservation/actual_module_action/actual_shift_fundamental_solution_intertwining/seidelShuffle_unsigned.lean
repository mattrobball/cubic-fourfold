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

public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api

import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelShuffle_content
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelShuffle_fibre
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

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
/-- Summing a function over words and subsets of positions, with normalization by the total factorial, equals summing its corresponding block values over exponent splittings and two words with their separate factorial normalizations. The only compatibility is pointwise equality on each matching partition. -/
theorem seidelShuffle_unsigned (degree : Index → ℕ) (mb : BulkMonomial[degree])
    (F : ∀ w : List Index, Finset (Fin w.length) → A)
    (blockValue : (BulkMonomial[degree] × BulkMonomial[degree]) → List Index → List Index → A) :
    let ex (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let words (m : BulkMonomial[degree]) := (ex m).toMultiset.toList.permutations.toFinset
    let fac (m : BulkMonomial[degree]) := (((ex m).toMultiset.toList.length.factorial : ℚ)⁻¹)
    (∀ (w : List Index) (U : Finset (Fin w.length)) (x : BulkMonomial[degree] × BulkMonomial[degree]),
      let l := U.sort (· ≤ ·)
      let r := Uᶜ.sort (· ≤ ·)
      let u := l.map w.get
      let v := r.map w.get
      (w : Multiset Index) = (ex mb).toMultiset →
      (u : Multiset Index) = (ex x.1).toMultiset →
      (v : Multiset Index) = (ex x.2).toMultiset →
      F w U = blockValue x u v) →
    fac mb • (∑ w ∈ words mb, ∑ U, F w U) =
      ∑ᶠ x : BulkMonomial[degree] × BulkMonomial[degree],
        if ex x.1 + ex x.2 = ex mb then
          fac x.1 • ∑ u ∈ words x.1, fac x.2 • ∑ v ∈ words x.2, blockValue x u v
        else 0 := by
  intro ex words fac h
  classical
  let B := BulkMonomial[degree]
  let valid (x : B × B) := ex x.1 + ex x.2 = ex mb
  let splits := (seidelBulkSplit_finite degree mb).toFinset
  have mem (x : B × B) : x ∈ splits ↔ valid x := Set.Finite.mem_toFinset _
  let piece (x : B × B) (w : List Index) (U : Finset (Fin w.length)) :=
    let u := (U.sort (· ≤ ·)).map w.get
    let v := (Uᶜ.sort (· ≤ ·)).map w.get
    if (u : Multiset Index) = (ex x.1).toMultiset ∧ (v : Multiset Index) = (ex x.2).toMultiset then
      blockValue x u v
    else 0
  have single (w : List Index) (hw : w ∈ words mb) (U : Finset (Fin w.length)) :
      F w U = ∑ x ∈ splits, piece x w U := by
    have he : (w : Multiset Index) = (ex mb).toMultiset := by
      have hp := List.mem_permutations.mp (List.mem_toFinset.mp hw)
      exact (show (w : Multiset Index) = ((ex mb).toMultiset.toList : Multiset Index) from
        Quot.sound hp).trans (Multiset.coe_toList _)
    obtain ⟨x, ⟨hx, hu, hv⟩, unique⟩ := seidelShuffle_content degree mb w U he
    rw [Finset.sum_eq_single_of_mem x ((mem x).mpr hx)]
    · exact (h w U x he hu hv).trans (if_pos ⟨hu, hv⟩).symm
    · intro y hy hne
      exact if_neg (fun hs => hne (unique y ⟨(mem y).mp hy, hs⟩))
  have regroup : (∑ w ∈ words mb, ∑ U, F w U) =
      ∑ x ∈ splits, ∑ w ∈ words mb, ∑ U, piece x w U := by
    rw [Finset.sum_comm (s := splits)]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_comm (s := splits)]
    exact Finset.sum_congr rfl fun U _ => single w hw U
  rw [regroup, Finset.smul_sum, finsum_eq_sum_of_support_subset _ (s := splits)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have he : ex x.1 + ex x.2 = ex mb := (mem x).mp hx
    rw [if_pos he]
    have eq := seidelShuffle_fibre (ex x.1).toMultiset (ex x.2).toMultiset (blockValue x)
    rw [← Finsupp.toMultiset_add, he] at eq
    exact eq
  · intro x hx
    exact (mem x).mpr (by by_contra hbad; exact hx (if_neg hbad))

end HodgeAtoms
