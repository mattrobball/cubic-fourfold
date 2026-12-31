module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
public import HodgeAtoms.Nodes.def.iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.product
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.product.api
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.bulk_ring
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.finite_decompositions_real
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Blueprint.Attr
import Mathlib.Tactic

/-!
The chamber ring, as a signed convolution ring of coefficient families. Reading the
coefficients of a completed element gives a series over the pairs (curve class, bulk monomial)
supported on the chamber cone, and this reading is multiplicative and injective.
-/

public noncomputable section

open scoped Classical

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

/-- The Koszul sign of a cons word is the sign of moving the head past the smaller odd labels. -/
theorem bulkKoszulSign_cons {J : Type*} [LinearOrder J] (w : J → ℤ) (x : J) (t : List J) :
    bulkKoszulSign w (x :: t).get =
      (-1) ^ (t.countP fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x)) *
        bulkKoszulSign w t.get := by
  have h := bulkKoszulSign_succ w (x :: t).get
  have h1 : (fun i => (x :: t).get (Fin.succ i)) = t.get :=
    funext fun i => by simp
  have h0 : (x :: t).get 0 = x := by simp
  rw [h1, h0] at h
  simpa [List.ofFn_get] using h

/-- The Koszul sign of an increasing list of odd labels, mapped to another ordered set, is the
sign of reversed pairs. -/
theorem bulkKoszulSign_sort_map_count {I J : Type*} [LinearOrder I] [LinearOrder J] (w : J → ℤ)
    (φ : I → J) (l : List I) (hl : l.Pairwise (· < ·)) (hw : ∀ i ∈ l, Odd (w (φ i))) :
    bulkKoszulSign w (l.map φ).get =
      (-1) ^ ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, (if i < j ∧ φ j < φ i then 1 else 0) := by
  induction l with
  | nil => simpa using bulkKoszulSign_empty w _
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ := List.pairwise_cons.mp hl
    have hnod : l.Nodup := hl'.imp fun h => ne_of_lt h
    have hxl : x ∉ l.toFinset := fun h => lt_irrefl x (hx x (List.mem_toFinset.mp h))
    have hcount : ((l.map φ).countP fun y => decide (Odd (w (φ x)) ∧ Odd (w y) ∧ y < φ x)) =
        ∑ j ∈ l.toFinset, (if x < j ∧ φ j < φ x then 1 else 0) := by
      have hgen : ∀ (p : J → Bool) (L : List I),
          (L.map φ).countP p = (L.map fun j => if p (φ j) then 1 else 0).sum := by
        intro p L
        induction L with
        | nil => simp
        | cons a L ih => simp [List.countP_cons, ih, add_comm]
      rw [hgen, ← List.sum_toFinset _ hnod]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := List.mem_toFinset.mp hj
      have h1 := hw x List.mem_cons_self
      have h2 := hw j (List.mem_cons_of_mem x hj')
      simp [h1, h2, hx j hj']
    have hRHS : (∑ i ∈ (x :: l).toFinset, ∑ j ∈ (x :: l).toFinset,
          if i < j ∧ φ j < φ i then (1 : ℕ) else 0) =
        ∑ j ∈ l.toFinset, (if x < j ∧ φ j < φ x then (1 : ℕ) else 0) +
          ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, (if i < j ∧ φ j < φ i then 1 else 0) := by
      rw [List.toFinset_cons, Finset.sum_insert hxl]
      congr 1
      · rw [Finset.sum_insert hxl]
        simp
      · rw [Finset.sum_congr rfl fun i _ => Finset.sum_insert hxl, Finset.sum_add_distrib,
          Finset.sum_eq_zero fun i hi => by
            have h1 : ¬ i < x := not_lt.mpr (hx i (List.mem_toFinset.mp hi)).le
            simp [h1]]
        simp
    rw [List.map_cons, bulkKoszulSign_cons, ih hl' fun i hi => hw i (List.mem_cons_of_mem x hi),
      hcount, ← pow_add, hRHS]

/-- The Koszul sign of a word is the Koszul sign of the subword of odd labels. -/
theorem bulkKoszulSign_filter_odd {J : Type*} [LinearOrder J] (w : J → ℤ) (l : List J) :
    bulkKoszulSign w l.get = bulkKoszulSign w (l.filter fun a => Odd (w a)).get := by
  induction l with
  | nil => simp [bulkKoszulSign_empty, List.filter_nil]
  | cons x t ih =>
    by_cases hodd : Odd (w x)
    · have hf : (x :: t).filter (fun a => Odd (w a)) =
          x :: t.filter (fun a => Odd (w a)) := by simp [hodd]
      have hcount : ∀ L : List J,
          (L.countP fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x)) =
            (L.filter (fun a => Odd (w a))).countP
              fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x) := by
        intro L
        rw [List.countP_filter]
        congr 1
        funext a
        by_cases h : Odd (w x) ∧ Odd (w a) ∧ a < x
        · simp [h]
        · simp [h]
      rw [hf, bulkKoszulSign_cons, bulkKoszulSign_cons, ih, hcount t]
    · have hf : (x :: t).filter (fun a => Odd (w a)) =
          t.filter (fun a => Odd (w a)) := by simp [hodd]
      have hzero : t.countP (fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x)) = 0 := by
        rw [List.countP_eq_zero]
        intro y _
        simp [hodd]
      rw [hf, ← ih, bulkKoszulSign_cons, hzero, pow_zero, one_mul]

end HodgeAtoms
