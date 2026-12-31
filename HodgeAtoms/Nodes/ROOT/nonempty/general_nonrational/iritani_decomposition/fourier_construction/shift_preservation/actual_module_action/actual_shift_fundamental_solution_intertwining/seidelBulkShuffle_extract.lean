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
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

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
/-- For a finite family of evaluations summed over a fixed finite support, if each evaluation extracts as a sum over a second finite support, the whole bulk coefficient extracts as the sum over the product of both supports. -/
theorem seidelBulkShuffle_extract
    {J M Q : Type} [Fintype J]
    (odd : Index → Bool) (m : Index →₀ ℕ)
    (b : M → Prop) (q : J → Q → Prop) [DecidablePred b]
    (hb : Set.Finite {x | b x}) (hq : ∀ j, Set.Finite {x | q j x})
    (eval : J → Q → List Index → A) (term : J → M → Q → A)
    (h : ∀ j p, q j p → descendantBulkCoefficient odd m (eval j p) =
      ∑ᶠ x, if b x then term j x p else 0) :
    descendantBulkCoefficient odd m (fun w => ∑ j, ∑ᶠ p, if q j p then eval j p w else 0) =
      ∑ j, ∑ᶠ t : M × Q, if b t.1 ∧ q j t.2 then term j t.1 t.2 else 0 := by
  classical
  have hsum : ∀ {X : Type} (s : Finset X) (f : X → List Index → A),
      descendantBulkCoefficient odd m (fun w => ∑ j ∈ s, f j w) =
        ∑ j ∈ s, descendantBulkCoefficient odd m (f j) := by
    intro X s
    refine Finset.induction_on s ?_ ?_
    · intro f
      simpa using (descendantBulkCoefficient_zero (R := A) odd m)
    · intro a s ha ih f
      simp only [Finset.sum_insert ha]
      rw [descendantBulkCoefficient_add, ih f]
  have hsum_univ (f : J → List Index → A) :
      descendantBulkCoefficient odd m (fun w => ∑ j, f j w) =
        ∑ j, descendantBulkCoefficient odd m (f j) := by
    simpa using hsum (Finset.univ : Finset J) f
  have hcurve (j : J) :
      descendantBulkCoefficient odd m (fun w => ∑ᶠ p, if q j p then eval j p w else 0) =
        ∑ p ∈ (hq j).toFinset, ∑ x ∈ hb.toFinset, term j x p := by
    have hfs : (fun w => ∑ᶠ p, if q j p then eval j p w else 0) =
        fun w => ∑ p ∈ (hq j).toFinset, eval j p w := by
      funext w
      have hsupp : Function.support (fun p => if q j p then eval j p w else 0) ⊆
          ↑(hq j).toFinset := by
        intro p hp
        by_contra hpnot
        have hnp : ¬ q j p := fun hqp => hpnot ((hq j).mem_toFinset.mpr hqp)
        simp [hnp] at hp
      rw [finsum_eq_sum_of_support_subset (fun p => if q j p then eval j p w else 0) hsupp]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hqp : q j p := (hq j).mem_toFinset.mp hp
      simp [hqp]
    rw [hfs]
    rw [hsum (hq j).toFinset (fun p w => eval j p w)]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hqp : q j p := (hq j).mem_toFinset.mp hp
    rw [h j p hqp]
    have hsupp : Function.support (fun x => if b x then term j x p else 0) ⊆
        ↑hb.toFinset := by
      intro x hx
      by_contra hxnot
      have hnb : ¬ b x := fun hbx => hxnot (hb.mem_toFinset.mpr hbx)
      simp [hnb] at hx
    rw [finsum_eq_sum_of_support_subset (fun x => if b x then term j x p else 0) hsupp]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hbx : b x := hb.mem_toFinset.mp hx
    simp [hbx]
  have hrhs (j : J) :
      (∑ᶠ t : M × Q, if b t.1 ∧ q j t.2 then term j t.1 t.2 else 0) =
        ∑ p ∈ (hq j).toFinset, ∑ x ∈ hb.toFinset, term j x p := by
    have hsupp : Function.support
        (fun t : M × Q => if b t.1 ∧ q j t.2 then term j t.1 t.2 else 0) ⊆
        ↑(hb.toFinset ×ˢ (hq j).toFinset) := by
      intro t ht
      by_contra htnot
      have hnotmem : t ∉ hb.toFinset ×ˢ (hq j).toFinset := htnot
      rw [Finset.mem_product] at hnotmem
      by_cases hb1 : b t.1
      · have hqnot : ¬ q j t.2 := by
          intro hq2
          exact hnotmem ⟨hb.mem_toFinset.mpr hb1, (hq j).mem_toFinset.mpr hq2⟩
        simp [hqnot] at ht
      · simp [hb1] at ht
    rw [finsum_eq_sum_of_support_subset
      (fun t : M × Q => if b t.1 ∧ q j t.2 then term j t.1 t.2 else 0) hsupp]
    have hif : (∑ t ∈ hb.toFinset ×ˢ (hq j).toFinset,
          if b t.1 ∧ q j t.2 then term j t.1 t.2 else 0) =
        ∑ t ∈ hb.toFinset ×ˢ (hq j).toFinset, term j t.1 t.2 := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [Finset.mem_product] at ht
      have hb1 : b t.1 := hb.mem_toFinset.mp ht.1
      have hq2 : q j t.2 := (hq j).mem_toFinset.mp ht.2
      simp [hb1, hq2]
    rw [hif, Finset.sum_product]
    exact Finset.sum_comm
  rw [hsum_univ (fun j w => ∑ᶠ p, if q j p then eval j p w else 0)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hcurve j, hrhs j]

end HodgeAtoms
