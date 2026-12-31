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

import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.chamber_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_sign
import TauCeti.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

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
/-- For one word without repeated odd indices and one subset of its positions, the descendant weight times the subset permutation sign and odd block crossing sign equals the sorted block sign times both descendant weights. The odd count in the second word is the cardinality of its odd support. -/
theorem seidelShuffle_sign (degree : Index → ℕ) (mb : BulkMonomial[degree])
    (w : List Index) (U : Finset (Fin w.length)) (x : BulkMonomial[degree] × BulkMonomial[degree]) :
    let odd := fun i => decide (degree i % 2 = 1)
    let ex (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let wt (x : BulkMonomial[degree]) (w : List Index) :=
      let n := (ex x).toMultiset.toList.countP odd
      (-1 : ℚ) ^ (n * (n - 1) / 2 + monomialInversionCount odd w)
    let block (x : BulkMonomial[degree] × BulkMonomial[degree]) :=
      bulkKoszulSign (fun i => (degree i : ℤ))
        ((ex x.1).toMultiset.sort (· ≤ ·) ++ (ex x.2).toMultiset.sort (· ≤ ·)).get
      let l := U.sort (· ≤ ·)
      let r := Uᶜ.sort (· ≤ ·)
      let u := l.map w.get
      let v := r.map w.get
      let sh := bulkKoszulSign (fun i => (degree (w.get i) : ℤ)) (l ++ r).get
      let z := (-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh
      (w : Multiset Index) = (ex mb).toMultiset →
      (u : Multiset Index) = (ex x.1).toMultiset →
      (v : Multiset Index) = (ex x.2).toMultiset →
      v.countP odd = x.2.2.card ∧
      wt mb w * (z : ℚ) = (block x : ℚ) * (wt x.1 u * wt x.2 v) := by
  classical
  intro odd ex wt block l r u v sh z hw hu hv
  let θ : Index → ℤ := fun i => (degree i : ℤ)
  let f := w.get
  let d := fun i => θ (f i)
  have hinj (i j : Fin w.length) (hi : Odd (d i)) (he : f i = f j) : i = j := by
    have hh : Odd (degree (f i)) := (Int.odd_natCast _).mp hi
    have hc : (Finset.univ.filter fun a => f a = f i).card ≤ 1 := by
      rw [← List.count_ofFn, show List.ofFn f = w from List.ofFn_get w,
        ← Multiset.coe_count, hw, Finsupp.count_toMultiset]
      change bulkIndexExponent (d := degree) mb (f i) ≤ 1
      rw [bulkIndexExponent_apply_odd degree mb ⟨f i, hh⟩]
      split <;> omega
    exact Finset.card_le_one.mp hc i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩)
  have perm : (l ++ r).Perm (List.finRange w.length) := by
    apply Multiset.coe_eq_coe.mp
    have hu' : U.val + Uᶜ.val = Finset.univ.val := by
      change (U.disjUnion Uᶜ disjoint_compl_right).val = _
      rw [Finset.disjUnion_eq_union, Finset.union_compl]
    change (↑l : Multiset (Fin w.length)) + (↑r : Multiset (Fin w.length)) = _
    dsimp only [l, r]
    rw [Finset.sort_eq, Finset.sort_eq, hu']
    simpa [List.ofFn_id] using (Fin.univ_val_map (id : Fin w.length → Fin w.length))
  have puv : (u ++ v).Perm w := by
    have h := perm.map w.get
    rw [List.map_append, List.map_get_finRange] at h
    exact h
  have pu : u.Perm ((ex x.1).toMultiset.sort (· ≤ ·)) :=
    Multiset.coe_eq_coe.mp (hu.trans (Multiset.sort_eq _ _).symm)
  have pv : v.Perm ((ex x.2).toMultiset.sort (· ≤ ·)) :=
    Multiset.coe_eq_coe.mp (hv.trans (Multiset.sort_eq _ _).symm)
  have cnt (t : List Index) (m : BulkMonomial[degree]) (ht : (t : Multiset Index) = (ex m).toMultiset) :
      (ex m).toMultiset.toList.countP odd = t.countP odd :=
    List.Perm.countP_eq _ (Multiset.coe_eq_coe.mp ((Multiset.coe_toList _).trans ht.symm))
  constructor
  · rw [← cnt v x.2 hv, show odd = fun i => decide (Odd (degree i)) by
       funext i; simp only [odd, Nat.odd_iff]]
    exact bulkIndexExponent_countP degree x.2
  have factor : bulkKoszulSign θ (u ++ v).get =
      bulkKoszulSign θ u.get * bulkKoszulSign θ v.get * block x := by
    have cross : monomialCrossCount θ u v =
        monomialCrossCount θ ((ex x.1).toMultiset.sort (· ≤ ·))
          ((ex x.2).toMultiset.sort (· ≤ ·)) := by
      rw [monomialCrossCount_def, monomialCrossCount_def]
      refine (pu.map _).sum_eq.trans ?_
      apply congrArg List.sum
      apply congrArg (fun g => ((ex x.1).toMultiset.sort (· ≤ ·)).map g)
      funext i
      exact List.Perm.countP_eq _ pv
    dsimp only [block, θ] at *
    rw [bulkKoszulSign_append_get, bulkKoszulSign_append_get,
      bulkKoszulSign_sort_get, bulkKoszulSign_sort_get, one_mul, one_mul, cross]
  let score := fun (t : List (Fin w.length)) =>
    bulkKoszulSign θ (t.map f).get * bulkKoszulSign d t.get
  let lt₁ := fun i j => decide (Odd (d i) ∧ Odd (d j) ∧ f j < f i)
  let lt₂ := fun i j => decide (Odd (d i) ∧ Odd (d j) ∧ j < i)
  let head := fun i (t : List (Fin w.length)) =>
    (-1 : ℤ) ^ t.countP (lt₁ i) * (-1 : ℤ) ^ t.countP (lt₂ i)
  have cons (i : Fin w.length) (t : List (Fin w.length)) :
      score (i :: t) = head i t * score t := by
    unfold score
    rw [List.map_cons]
    rw [bulkKoszulSign_cons, bulkKoszulSign_cons, List.countP_map]
    exact mul_mul_mul_comm _ _ _ _
  let pair := fun i j =>
    (-1 : ℤ) ^ (if lt₁ i j then 1 else 0 : ℕ) * (-1 : ℤ) ^ (if lt₂ i j then 1 else 0 : ℕ)
  have step (i j : Fin w.length) (t : List (Fin w.length)) :
      head i (j :: t) = head i t * pair i j := by
    dsimp only [head, pair]
    rw [List.countP_cons, List.countP_cons, pow_add, pow_add, mul_mul_mul_comm]
  have sym (i j : Fin w.length) : pair i j = pair j i := by
    by_cases hi : Odd (d i)
    · by_cases hj : Odd (d j)
      · by_cases h : i = j
        · subst j; rfl
        have hf : f i ≠ f j := fun e => h (hinj i j hi e)
        rcases lt_or_gt_of_ne h with h|h <;> rcases lt_or_gt_of_ne hf with g|g <;>
          simp [pair, lt₁, lt₂, hi, hj, h, g, not_lt_of_ge h.le, not_lt_of_ge g.le]
      · simp [pair, lt₁, lt₂, hj]
    · simp [pair, lt₁, lt₂, hi]
  have same (a b : List (Fin w.length)) (p : a.Perm b) : score a = score b := by
    induction p with
    | nil => rfl
    | cons i p ih =>
      rw [cons, cons, ih]
      simp only [head, List.Perm.countP_eq (lt₁ i) p, List.Perm.countP_eq (lt₂ i) p]
    | swap i j t =>
      rw [cons, cons, cons, cons, step, step, sym i j]
      ac_rfl
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have cocycle : bulkKoszulSign θ (u ++ v).get * sh = bulkKoszulSign θ w.get := by
    have hh := same _ _ perm
    dsimp only [score, f] at hh
    rw [List.map_append, List.map_get_finRange,
      bulkQDETRRKoszulSorted d _ (List.pairwise_le_finRange _), mul_one] at hh
    exact hh
  have sq : sh * sh = 1 := by
    change bulkKoszulSign d (l ++ r).get * bulkKoszulSign d (l ++ r).get = 1
    rw [bulkKoszulSign_pow_eq, ← mul_pow]
    simp
  have word (t : List Index) : (-1 : ℤ) ^ monomialInversionCount odd t = bulkKoszulSign θ t.get := by
    induction t with
    | nil => rw [monomialInversionCount_eq_tails, bulkKoszulSign_empty]; simp
    | cons i t ih =>
      rw [monomialInversionCount_eq_tails] at ih ⊢
      rw [List.tails_cons, List.map_cons, List.sum_cons, pow_add, ih, bulkKoszulSign_cons]
      have hcount : (if odd i then t.countP (fun j => odd j && decide (j < i)) else 0) =
          t.countP (fun j => decide (Odd (θ i) ∧ Odd (θ j) ∧ j < i)) := by
        by_cases h : degree i % 2 = 1
        · simp [odd, θ, Int.odd_natCast, Nat.odd_iff, h]
        · simp [odd, θ, Int.odd_natCast, Nat.odd_iff, h]
      exact congrArg (fun n => (-1 : ℤ)^n * bulkKoszulSign θ t.get) hcount
  have turn : bulkKoszulSign θ w.get * sh =
      bulkKoszulSign θ u.get * bulkKoszulSign θ v.get * block x := by
    rw [← cocycle, mul_assoc, sq, mul_one, factor]
  have tn : (ex mb).toMultiset.toList.countP odd = u.countP odd + v.countP odd := by
    rw [cnt w mb hw, ← List.Perm.countP_eq odd puv, List.countP_append]
  dsimp only [wt, z]
  rw [tn, cnt u x.1 hu, cnt v x.2 hv, ← Nat.choose_two_right, ← Nat.choose_two_right,
    ← Nat.choose_two_right, Nat.add_choose_two]
  have main : (-1 : ℤ) ^ ((u.countP odd).choose 2 + (v.countP odd).choose 2 +
      u.countP odd * v.countP odd + monomialInversionCount odd w) *
      ((-1 : ℤ) ^ (u.countP odd * v.countP odd) * sh) =
      block x * ((-1 : ℤ) ^ ((u.countP odd).choose 2 + monomialInversionCount odd u) *
        (-1 : ℤ) ^ ((v.countP odd).choose 2 + monomialInversionCount odd v)) := by
    have cancel : (-1 : ℤ) ^ (u.countP odd * v.countP odd) *
        (-1 : ℤ) ^ (u.countP odd * v.countP odd) = 1 := by rw [← mul_pow]; simp
    simp only [pow_add, word]
    linear_combination
      (-1 : ℤ) ^ (u.countP odd).choose 2 * (-1 : ℤ) ^ (v.countP odd).choose 2 *
        ((-1 : ℤ) ^ (u.countP odd * v.countP odd))^2 * turn +
      (-1 : ℤ) ^ (u.countP odd).choose 2 * (-1 : ℤ) ^ (v.countP odd).choose 2 *
        (bulkKoszulSign θ u.get * bulkKoszulSign θ v.get * block x) * cancel
  exact_mod_cast main

end HodgeAtoms
