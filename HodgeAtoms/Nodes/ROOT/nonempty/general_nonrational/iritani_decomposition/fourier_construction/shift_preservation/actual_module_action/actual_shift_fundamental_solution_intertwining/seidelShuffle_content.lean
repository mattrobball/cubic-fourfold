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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_antidiagonal
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split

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
/-- For a word of prescribed bulk content, the positions selected by any subset and its complement have a unique pair of bulk contents adding to the original exponent. -/
theorem seidelShuffle_content (degree : Index → ℕ) (mb : BulkMonomial[degree])
    (w : List Index) (U : Finset (Fin w.length)) :
    let ex (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    (w : Multiset Index) = (ex mb).toMultiset →
    ∃! x : BulkMonomial[degree] × BulkMonomial[degree],
      ex x.1 + ex x.2 = ex mb ∧
      (((U.sort (· ≤ ·)).map w.get : List Index) : Multiset Index) = (ex x.1).toMultiset ∧
      (((Uᶜ.sort (· ≤ ·)).map w.get : List Index) : Multiset Index) = (ex x.2).toMultiset := by
  classical
  intro ex hw
  let a : Multiset Index := ((U.sort (· ≤ ·)).map w.get : List Index)
  let b : Multiset Index := ((Uᶜ.sort (· ≤ ·)).map w.get : List Index)
  have hab : a + b = (ex mb).toMultiset := by
    change Multiset.map w.get (↑(U.sort (· ≤ ·)) : Multiset _) +
      Multiset.map w.get (↑(Uᶜ.sort (· ≤ ·)) : Multiset _) = _
    have hu : U.val + Uᶜ.val = Finset.univ.val := by
      change (U.disjUnion Uᶜ disjoint_compl_right).val = _
      rw [Finset.disjUnion_eq_union, Finset.union_compl]
    rw [Finset.sort_eq, Finset.sort_eq, ← Multiset.map_add, hu,
      Fin.univ_val_map, List.ofFn_get, hw]
  have hadd : a.toFinsupp + b.toFinsupp = ex mb := by
    rw [← Multiset.toFinsupp_add, hab, Finsupp.toMultiset_toFinsupp]
  let t := (a.toFinsupp, b.toFinsupp)
  have ht : t ∈ Finset.antidiagonal (ex mb) := Finset.HasAntidiagonal.mem_antidiagonal.mpr hadd
  let F := fun u v : Index →₀ ℕ => if (u,v) = t then (1 : ℕ) else 0
  have hsum : (∑ p ∈ Finset.antidiagonal mb.1, ∑ r ∈ mb.2.powerset,
      F (ex (p.1, mb.2 \ r)) (ex (p.2, r))) = 1 := by
    refine (sum_bulkIndexExponent_split degree mb F).trans ?_
    change (∑ x ∈ Finset.antidiagonal (ex mb), if x = t then (1 : ℕ) else 0) = 1
    rw [Finset.sum_ite_eq', if_pos ht]
  have hex : ∃ x y : BulkMonomial[degree], (ex x, ex y) = t := by
    by_contra h
    have hz (x y : BulkMonomial[degree]) : F (ex x) (ex y) = 0 :=
      if_neg (fun e => h ⟨x, y, e⟩)
    simp only [hz, Finset.sum_const_zero] at hsum
    exact Nat.zero_ne_one hsum
  obtain ⟨x, y, hxy⟩ := hex
  obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
  refine ⟨(x,y), ?_, ?_⟩
  · change ex x + ex y = ex mb ∧ a = (ex x).toMultiset ∧ b = (ex y).toMultiset
    rw [hx, hy, Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset]
    exact ⟨hadd, rfl, rfl⟩
  · rintro ⟨z,t'⟩ ⟨_, hz, ht'⟩
    apply Prod.ext
    · apply bulkIndexExponent_injective degree
      exact (Finsupp.toMultiset_toFinsupp (ex z)).symm.trans
        ((congrArg Multiset.toFinsupp hz.symm).trans hx.symm)
    · apply bulkIndexExponent_injective degree
      exact (Finsupp.toMultiset_toFinsupp (ex t')).symm.trans
        ((congrArg Multiset.toFinsupp ht'.symm).trans hy.symm)

end HodgeAtoms
