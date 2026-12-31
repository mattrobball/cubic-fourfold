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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelShuffle_unsigned
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelShuffle_sign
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
/-- For one function of a block length in odd letters and two ordered words, the normalized signed sum over subsets of positions is the sum over bulk splittings of the two successive normalized word extractions, with the Koszul sign of the concatenation of sorted blocks. -/
theorem seidelBulkShuffle_partition
    (degree : Index → ℕ) (mb : BulkMonomial[degree]) (K : ℕ → List Index → List Index → A) :
    let odd := fun i => decide (degree i % 2 = 1)
    let ex (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let eval (w : List Index) :=
      ∑ U : Finset (Fin w.length),
        let l := U.sort (· ≤ ·)
        let r := Uᶜ.sort (· ≤ ·)
        let u := l.map w.get
        let v := r.map w.get
        let sh := bulkKoszulSign (fun i => (degree (w.get i) : ℤ)) (l ++ r).get
        let z := (-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh
        (z : A) * K (v.countP odd) u v
    descendantBulkCoefficient odd (ex mb) eval =
      ∑ᶠ x : BulkMonomial[degree] × BulkMonomial[degree],
        if ex x.1 + ex x.2 = ex mb then
          let sgn := bulkKoszulSign (fun i => (degree i : ℤ))
            ((ex x.1).toMultiset.sort (· ≤ ·) ++ (ex x.2).toMultiset.sort (· ≤ ·)).get
          (sgn : A) * descendantBulkCoefficient odd (ex x.1) fun u =>
            descendantBulkCoefficient odd (ex x.2) (K x.2.2.card u)
        else 0 := by
  intro odd ex eval
  classical
  let wt (x : BulkMonomial[degree]) (w : List Index) :=
      let n := (ex x).toMultiset.toList.countP odd
      (-1 : ℚ) ^ (n * (n - 1) / 2 + monomialInversionCount odd w)
  let block (x : BulkMonomial[degree] × BulkMonomial[degree]) :=
      bulkKoszulSign (fun i => (degree i : ℤ))
        ((ex x.1).toMultiset.sort (· ≤ ·) ++ (ex x.2).toMultiset.sort (· ≤ ·)).get
  let F (w : List Index) (U : Finset (Fin w.length)) :=
      let l := U.sort (· ≤ ·)
      let r := Uᶜ.sort (· ≤ ·)
      let u := l.map w.get
      let v := r.map w.get
      let sh := bulkKoszulSign (fun i => (degree (w.get i) : ℤ)) (l ++ r).get
      let z := (-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh
      wt mb w • ((z : A) * K (v.countP odd) u v)
  let blockValue (x : BulkMonomial[degree] × BulkMonomial[degree]) (u v : List Index) :=
    (block x : A) * (wt x.1 u • (wt x.2 v • K x.2.2.card u v))
  have ok (m : BulkMonomial[degree]) : ¬ ∃ i ∈ (ex m).support, odd i = true ∧ 1 < ex m i := by
    rintro ⟨i, _, ho, hi⟩
    have hi' : Odd (degree i) := Nat.odd_iff.mpr (of_decide_eq_true ho)
    have h := bulkIndexExponent_apply_odd degree m ⟨i, hi'⟩
    change ex m i = _ at h
    rw [h] at hi
    split at hi <;> omega
  have h := seidelShuffle_unsigned degree mb F blockValue
  refine Eq.trans ?_ ((h ?_).trans ?_)
  · rw [descendantBulkCoefficient_eq_sum_words odd (ex mb) eval (ok mb)]
    refine congrArg _ (Finset.sum_congr (by congr 1 <;> apply Subsingleton.elim) fun w _ => ?_)
    dsimp only [eval]
    rw [Finset.smul_sum]
  · intro w U x l r u v hw hu hv
    obtain ⟨hc, hs⟩ := seidelShuffle_sign degree mb w U x hw hu hv
    let sh := bulkKoszulSign (fun i => (degree (w.get i) : ℤ)) (l ++ r).get
    let z := (-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh
    change v.countP odd = _ at hc
    change wt mb w * (z : ℚ) = (block x : ℚ) * (wt x.1 u * wt x.2 v) at hs
    change wt mb w • ((z : A) * K (v.countP odd) u v) =
      (block x : A) * (wt x.1 u • (wt x.2 v • K x.2.2.card u v))
    have cast (z : ℤ) (a : A) : (z : A) * a = (z : ℚ) • a := by
      rw [Algebra.smul_def, map_intCast]
    rw [hc, cast, cast, smul_smul, smul_smul, smul_smul, hs, mul_assoc]
  · refine finsum_congr fun x => if_congr Iff.rfl ?_ rfl
    rw [descendantBulkCoefficient_eq_sum_words odd (ex x.1) _ (ok x.1)]
    rw [mul_smul_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr (by dsimp only; congr 1 <;> apply Subsingleton.elim) fun u _ => ?_)
    rw [descendantBulkCoefficient_eq_sum_words odd (ex x.2) _ (ok x.2)]
    rw [smul_comm, mul_smul_comm]
    refine congrArg _ ?_
    rw [Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr (by dsimp only; congr 1 <;> apply Subsingleton.elim) fun v _ => ?_
    rfl

end HodgeAtoms
