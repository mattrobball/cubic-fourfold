module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.perm_homogeneous
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_unit_vanishing

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical BigOperators

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Counting odd inversions of `List.ofFn ℓ` via `List.tails` equals the double sum over
`a < b` of odd inversions `ℓ b < ℓ a`. -/
theorem list_ofFn_tails_inversions {α : Type*} [LinearOrder α] (odd : α → Bool) :
    ∀ (n : ℕ) (ℓ : Fin n → α),
      ((List.ofFn ℓ).tails.map fun tail =>
        match tail with
        | [] => 0
        | a :: rest => if odd a then rest.countP (fun b => odd b && decide (b < a)) else 0).sum =
      ∑ a : Fin n, ∑ b : Fin n,
        if a < b ∧ odd (ℓ a) = true ∧ odd (ℓ b) = true ∧ ℓ b < ℓ a then 1 else 0 := by
  have hcount : ∀ (k : ℕ) (f : Fin k → α) (p : α → Bool),
      (List.ofFn f).countP p = ∑ i : Fin k, if p (f i) = true then 1 else 0 := by
    intro k
    induction k with
    | zero => intro f p; simp
    | succ k ih =>
      intro f p
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]
      cases p (f 0) <;> simp [Nat.add_comm]
  intro n
  induction n with
  | zero => intro ℓ; simp
  | succ n ih =>
    intro ℓ
    rw [List.ofFn_succ, List.tails_cons, List.map_cons, List.sum_cons,
      ih (fun i => ℓ i.succ), Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
      by_cases h0 : odd (ℓ 0) = true
      · rw [ite_eq_left h0, hcount]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hlt : (0 : Fin (n + 1)) < b.succ := Fin.succ_pos b
        simp [hlt, h0]
      · rw [ite_eq_right h0]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [h0]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_succ]
      have hnot : ¬ a.succ < (0 : Fin (n + 1)) := not_lt.mpr (Fin.zero_le a.succ)
      rw [ite_eq_right (fun h => hnot h.1), zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.succ_lt_succ_iff]

/-- Modulo 2, the pairwise sum `∑_{b < a} f a * f b` equals `C(o, 2) = o * (o - 1) / 2` where
`o` is the number of indices `a` with `f a` odd. -/
theorem sum_deg_lt_mod_two : ∀ (n : ℕ) (f : Fin n → ℕ),
    ((∑ a : Fin n, f a * ∑ b ∈ Finset.univ.filter (· < a), f b : ℕ) : ZMod 2) =
      (((Finset.univ.filter fun a : Fin n => Odd (f a)).card *
        ((Finset.univ.filter fun a : Fin n => Odd (f a)).card - 1) / 2 : ℕ) : ZMod 2) := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    have hprev_sum : (∑ a : Fin n, f a.castSucc *
        ∑ b ∈ Finset.univ.filter (· < a.castSucc), f b) =
      ∑ a : Fin n, f a.castSucc *
        ∑ b ∈ Finset.univ.filter (· < a), f b.castSucc := by
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      symm
      refine Finset.sum_bij (fun (b : Fin n) _ => b.castSucc) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact Fin.castSucc_lt_castSucc_iff.mpr hb
      · intro b₁ _ b₂ _ h; exact Fin.castSucc_inj.mp h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hlt : b.val < n := lt_trans hb a.isLt
        refine ⟨⟨b.val, hlt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hb
      · intro _ _; rfl
    have hlast_sum : (∑ b ∈ Finset.univ.filter (· < Fin.last n), f b) =
        ∑ b : Fin n, f b.castSucc := by
      symm
      refine Finset.sum_bij (fun (b : Fin n) _ => b.castSucc) ?_ ?_ ?_ ?_
      · intro b _; simp [Fin.castSucc_lt_last]
      · intro b₁ _ b₂ _ h; exact Fin.castSucc_inj.mp h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hlt : b.val < n := hb
        refine ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    let cPrev := (Finset.univ.filter fun a : Fin n => Odd (f a.castSucc)).card
    have hlast_mod : ((∑ b : Fin n, f b.castSucc : ℕ) : ZMod 2) = (cPrev : ZMod 2) := by
      dsimp only [cPrev]
      rw [Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : Odd (f b.castSucc)
      · rw [ite_eq_left hb, Nat.cast_one, (ZMod.natCast_eq_one_iff_odd).mpr hb]
      · rw [ite_eq_right hb, Nat.cast_zero,
          (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp hb)]
    have hcard_eq : (Finset.univ.filter fun a : Fin (n + 1) => Odd (f a)).card =
        cPrev + if Odd (f (Fin.last n)) then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
    have hsplit : (∑ a : Fin (n + 1), f a * ∑ b ∈ Finset.univ.filter (· < a), f b) =
        (∑ a : Fin n, f a.castSucc * ∑ b ∈ Finset.univ.filter (· < a), f b.castSucc) +
          f (Fin.last n) * ∑ b : Fin n, f b.castSucc := by
      rw [Fin.sum_univ_castSucc, hprev_sum, hlast_sum]
    rw [hsplit, Nat.cast_add, ih (fun a => f a.castSucc), Nat.cast_mul, hlast_mod, hcard_eq]
    by_cases hlast : Odd (f (Fin.last n))
    · rw [ite_eq_left hlast, (ZMod.natCast_eq_one_iff_odd).mpr hlast, one_mul]
      have htri : (cPrev + 1) * (cPrev + 1 - 1) / 2 = cPrev * (cPrev - 1) / 2 + cPrev := by
        rcases Nat.eq_zero_or_pos cPrev with h0 | hpos
        · rw [h0]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          rw [hk]
          have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          simp only [Nat.add_sub_cancel]
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
          simp [Nat.succ_eq_add_one]
      rw [htri, Nat.cast_add]
    · rw [ite_eq_right hlast, add_zero,
        (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp hlast), zero_mul, add_zero]

/-- The permutation of `Fin (3 + m)` placing the third marking at the end has Koszul sign
`(-1)^(if Odd (d_2) then o else 0)` where `o` is the number of odd degrees among the last `m`
markings. -/
theorem bulkKoszulSign_snoc_to_third (m : ℕ) (di dj dk : ℕ) (dℓ : Fin m → ℕ) :
    let dAll : Fin (3 + m) → ℕ := Fin.append ![di, dj, dk] dℓ
    ∃ σ : Equiv.Perm (Fin (3 + m)),
      σ ⟨0, by omega⟩ = Fin.castAdd m ⟨0, by omega⟩ ∧
      σ ⟨1, by omega⟩ = Fin.castAdd m ⟨1, by omega⟩ ∧
      (∀ t : Fin m, σ ⟨t.val + 2, by have := t.isLt; omega⟩ = Fin.natAdd 3 t) ∧
      σ ⟨2 + m, by omega⟩ = Fin.castAdd m ⟨2, by omega⟩ ∧
      (bulkKoszulSign (fun a => (dAll a : ℤ)) σ : ℂ) =
        (-1 : ℂ) ^ (if Odd dk then
          (Finset.univ.filter fun t : Fin m => Odd (dℓ t)).card else 0) := by
  intro dAll
  let σfun : Fin (3 + m) → Fin (3 + m) := fun a =>
    if a.val = 0 then ⟨0, by omega⟩
    else if a.val = 1 then ⟨1, by omega⟩
    else if h : a.val < 2 + m then ⟨a.val + 1, by omega⟩
    else ⟨2, by omega⟩
  let σinv : Fin (3 + m) → Fin (3 + m) := fun b =>
    if b.val = 0 then ⟨0, by omega⟩
    else if b.val = 1 then ⟨1, by omega⟩
    else if b.val = 2 then ⟨2 + m, by omega⟩
    else ⟨b.val - 1, by have := b.isLt; omega⟩
  let σ : Equiv.Perm (Fin (3 + m)) :=
    { toFun := σfun
      invFun := σinv
      left_inv := fun a => by
        apply Fin.ext
        have ha := a.isLt
        dsimp only [σfun, σinv]
        by_cases h0 : a.val = 0
        · simp [h0]
        · by_cases h1 : a.val = 1
          · simp [h1]
          · by_cases hm : a.val < 2 + m
            · simp [h0, h1, hm]
            · simp [h0, h1, hm]
              omega
      right_inv := fun b => by
        apply Fin.ext
        have hb := b.isLt
        dsimp only [σfun, σinv]
        by_cases h0 : b.val = 0
        · simp [h0]
        · by_cases h1 : b.val = 1
          · simp [h1]
          · by_cases h2 : b.val = 2
            · simp [h2]
              have hne1 : 2 + m ≠ 1 := by omega
              simp [hne1]
            · simp [h0, h1, h2]
              have hne0 : b.val - 1 ≠ 0 := by omega
              have hlt : b.val - 1 < 2 + m := by omega
              simp [hne0, hlt]
              omega }
  have hσ_val : ∀ a : Fin (3 + m), (σ a).val =
      if a.val = 0 then 0 else if a.val = 1 then 1 else if a.val < 2 + m then a.val + 1 else 2 := by
    intro a
    change (σfun a).val = _
    dsimp only [σfun]
    by_cases h0 : a.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : a.val = 1
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases hm : a.val < 2 + m
        · rw [dite_eq_left hm, ite_eq_left hm]
        · rw [dite_eq_right hm, ite_eq_right hm]
  have hσ0 : σ ⟨0, by omega⟩ = Fin.castAdd m ⟨0, by omega⟩ := by
    apply Fin.ext; rw [hσ_val]; simp
  have hσ1 : σ ⟨1, by omega⟩ = Fin.castAdd m ⟨1, by omega⟩ := by
    apply Fin.ext; rw [hσ_val]; simp
  have hσt : ∀ t : Fin m, σ ⟨t.val + 2, by have := t.isLt; omega⟩ = Fin.natAdd 3 t := fun t => by
    have ht := t.isLt
    apply Fin.ext
    rw [hσ_val]
    have hne1 : t.val + 2 ≠ 1 := by omega
    have hlt : t.val + 2 < 2 + m := by omega
    simp [hne1, hlt]; omega
  have hσlast : σ ⟨2 + m, by omega⟩ = Fin.castAdd m ⟨2, by omega⟩ := by
    apply Fin.ext
    rw [hσ_val]
    have hne1 : 2 + m ≠ 1 := by omega
    simp [hne1]
  refine ⟨σ, hσ0, hσ1, hσt, hσlast, ?_⟩
  rw [bulkKoszulSign.eq_def]
  push_cast
  congr 1
  have hpair_lt : ∀ a b : Fin (3 + m), a < b ∧ σ b < σ a ↔
      b.val = 2 + m ∧ 2 ≤ a.val ∧ a.val < 2 + m := by
    intro a b
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    change a.val < b.val ∧ (σ b).val < (σ a).val ↔ _
    rw [hσ_val a, hσ_val b]
    split_ifs <;> omega
  have hd2 : dAll (Fin.castAdd m ⟨2, by omega⟩) = dk := by
    dsimp only [dAll]; rw [Fin.append_left]; rfl
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (⟨2 + m, by omega⟩ : Fin (3 + m))]
  · by_cases hk : Odd dk
    · rw [ite_eq_left hk, Finset.card_filter]
      have hsub : (∑ a : Fin (3 + m),
          if a < ⟨2 + m, by omega⟩ ∧ Odd ((dAll (σ a) : ℤ)) ∧
            Odd ((dAll (σ ⟨2 + m, by omega⟩) : ℤ)) ∧
            σ ⟨2 + m, by omega⟩ < σ a then 1 else 0) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin (3 + m) => 2 ≤ a.val ∧ a.val < 2 + m),
            if Odd (dAll (σ a)) then 1 else 0 := by
        rw [← Finset.sum_subset
          (Finset.filter_subset (fun a : Fin (3 + m) => 2 ≤ a.val ∧ a.val < 2 + m) Finset.univ)]
        · refine Finset.sum_congr rfl fun a ha => ?_
          obtain ⟨ha2, ham⟩ := (Finset.mem_filter.mp ha).2
          have hlt : a < ⟨2 + m, by omega⟩ ∧ σ ⟨2 + m, by omega⟩ < σ a :=
            (hpair_lt a ⟨2 + m, by omega⟩).mpr ⟨rfl, ha2, ham⟩
          rw [hσlast] at hlt ⊢
          rw [hd2]
          have hlt2 : Fin.castAdd m 2 < σ a := hlt.2
          have hkZ : Odd ((dk : ℤ)) := by simpa using hk
          simp [hlt.1, hlt2, hkZ]
        · intro a _ hna
          have hnot : ¬ (a < ⟨2 + m, by omega⟩ ∧ σ ⟨2 + m, by omega⟩ < σ a) := by
            rw [hpair_lt]
            intro h
            exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h.2.1, h.2.2⟩)
          exact ite_eq_right fun h => hnot ⟨h.1, h.2.2.2⟩
      rw [hsub]
      refine Finset.sum_bij (fun (a : Fin (3 + m)) (ha : a ∈ _) =>
        (⟨a.val - 2, by have := (Finset.mem_filter.mp ha).2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (Finset.mem_filter.mp ha₁).2
        have h2 := (Finset.mem_filter.mp ha₂).2
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro t _
        have ht := t.isLt
        refine ⟨⟨t.val + 2, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          Fin.ext (by simp)⟩
      · intro a ha
        obtain ⟨ha2, ham⟩ := (Finset.mem_filter.mp ha).2
        have hσa : σ a = Fin.natAdd 3 ⟨a.val - 2, by omega⟩ := by
          apply Fin.ext
          rw [hσ_val a]
          have hne0 : a.val ≠ 0 := by omega
          have hne1 : a.val ≠ 1 := by omega
          simp [hne0, hne1, ham]; omega
        rw [hσa]
        simp only [dAll, Fin.append_right]
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hσlast, hd2]
      have hk' : ¬ Odd ((dk : ℤ)) := by simpa using hk
      simp [hk']
  · intro b _ hb
    refine Finset.sum_eq_zero fun a _ => ?_
    have hnot : ¬ (a < b ∧ σ b < σ a) := by
      rw [hpair_lt]
      intro h
      exact hb (Fin.ext h.1)
    exact ite_eq_right fun h => hnot ⟨h.1, h.2.2.2⟩
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Poincaré pairing of `OrdinaryFundamentalSolutionInputs` agrees with the Poincaré form of
`quantumPoincareBasis` under the cochain model comparison equivalence. -/
theorem ordinaryFundamentalSolution_pairing_eq_quantumPoincare
    (Y : SmoothProjectiveComplexVariety) {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x y : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    let eCoh := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    B (eCoh x) (eCoh y) = (quantumPoincareBasis Y φ).2.2 x y := by
  intro eCoh
  have heCoh : eCoh = complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) := by
    dsimp only [eCoh]
    rw [complexBettiToTauCeti.eq_def]
    refine congrArg DirectSum.congrLinearEquiv (funext fun r => ?_)
    rw [complexBettiCompare.eq_def]
    rfl
  let : FiniteDimensional ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Finite.of_basis ((quantumPoincareBasis Y φ).1.map eCoh)
  let Pform : LinearMap.BilinForm ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    (canonicalPoincarePairing Y).1.compl₁₂
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm.toLinearMap
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm.toLinearMap
  have hPnd : Pform.Nondegenerate := by
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have h0 : (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm u = 0 :=
        (canonicalPoincarePairing Y).2.1 _ fun z => by
          simpa [Pform] using hu (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) z)
      simpa using congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) h0
    · have h0 : (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm v = 0 :=
        (canonicalPoincarePairing Y).2.2 _ fun z => by
          simpa [Pform] using hv (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) z)
      simpa using congrArg (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))) h0
  let Pequiv := Pform.toDual hPnd
  have hPval : ∀ a b : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      Pequiv (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) a)
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) b) =
      ((descendantCorrelators Y 3 (fun _ => 0)).2 0 ![a, b, 1] : ℚ) := by
    intro a b
    let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    have hcmp : ∀ (w : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (r : ℕ),
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) r).hom
          ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm w r) = w r := by
      intro w r
      have hfwd : ∀ (u : DirectSum ℕ fun s => Singular.Cohomology ℂ
          (TopCat.of (ComplexPoint Y.over)) s),
          (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) u) r =
            (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) r).symm (u r) := fun u => by
        rw [complexBettiToTauCeti.eq_def, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply]
        rfl
      have h2 := hfwd ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm w)
      rw [LinearEquiv.apply_symm_apply] at h2
      have h3 : (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm w r =
          complexBettiCompare (TopCat.of (ComplexPoint Y.over)) r (w r) :=
        (LinearEquiv.symm_apply_eq _).mp h2.symm
      rw [h3, complexBettiCompare.eq_def]
      exact ConcreteCategory.congr_hom
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) r).inv_hom_id (w r)
    change Pform _ _ = _
    dsimp only [Pform]
    rw [LinearMap.compl₁₂_apply, canonicalPoincarePairing_apply]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [← rationalToComplexMap_mul, integration_eq_mixedKroneckerPairing, hcmp,
      descendantNumericalCorrelator_zero, descendantCorrelators_one_cast_eq_primaryCorrelator]
    have hvec : (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
          ![a, b, 1]) =
        ![DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) a,
          DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) b, 1] := by
      funext i
      fin_cases i <;> simp [rationalToComplexMap_one]
    rw [hvec]
    have hdeg := degreeZero_threePoint_correlator Y (TopologicalSpace.dim Y.over.left)
      ![DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) a,
        DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) b, 1]
    dsimp only at hdeg
    rw [hdeg, externalCupProduct_id_three, mul_one, ← rationalToComplexMap_mul,
      rationalFundamentalClass_eq_analytic_orientation]
    rfl
  have hIn' : OrdinaryFundamentalSolutionInputs Y Pequiv cor := by
    rw [OrdinaryFundamentalSolutionInputs.eq_def] at hIn ⊢
    exact ⟨hPval, hIn.2.1, hIn.2.2⟩
  have hBeq : B = Pequiv :=
    ((ordinaryFundamentalSolutionInputs_unique_and_unit Y).1 B Pequiv cor cor hIn hIn').1
  rw [hBeq]
  change Pform (eCoh x) (eCoh y) = _
  dsimp only [Pform]
  rw [LinearMap.compl₁₂_apply, heCoh, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, quantumPoincareBasis_snd]

/-- At cotangent power zero, the correlator of `OrdinaryFundamentalSolutionInputs` equals the
numerical primary correlator with the test class appended at the last marking. -/
theorem ordinaryCorrelator_zero_eq_numericalPrimaryCorrelator
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
    (xs : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d 0 (List.ofFn xs) y =
      numericalPrimaryCorrelator Y (n + 1) d (Fin.snoc xs y) := by
  rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 n xs y]
  have hzero : Fin.snoc (fun _ : Fin n => (0 : ℕ)) 0 = fun _ : Fin (n + 1) => 0 := by
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i
  rw [hzero]
  have heq : complexDescendantCorrelator Y (n + 1) (fun _ => 0) d =
      numericalPrimaryCorrelator Y (n + 1) d := by
    refine (existsUnique_complexDescendantCorrelator Y (n + 1) (fun _ => 0) d).unique
      (fun x => complexDescendantCorrelator_rational Y (n + 1) (fun _ => 0) d x) ?_
    intro x
    have hfin := representedStableMapHomologyClasses_finite Y d
    rw [numericalPrimaryCorrelator_eq_sum Y (n + 1) d hfin.toFinset
        (fun _ => Set.Finite.mem_toFinset hfin),
      descendantCorrelators_snd_apply, Rat.cast_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact (descendantCorrelators_one_cast_eq_primaryCorrelator Y (n + 1) β x).symm
  rw [heq]

/-- Pairing `bulkProdOrd` on two basis elements with a third basis element gives
`bulkCorrelatorCoefficient` when no odd basis element repeats in `P`, and `0` otherwise. -/
theorem bulkProdOrd_pairing_eq_bulkCorrelatorCoefficient
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i j k : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.structureMap)
    (P : Fin (L + 1) →₀ ℕ) :
    let eCoh := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let bas := (quantumPoincareBasis Y φ).1.map eCoh
    B (bulkProdOrd Y bas (fun t => decide (deg t % 2 = 1)) B cor
        (bas i) (decide (deg i % 2 = 1)) (bas j) d P) (bas k) =
      if ∀ t, Odd (deg t) → P t ≤ 1 then
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k d P
      else 0 := by
  intro eCoh bas
  let odd : Fin (L + 1) → Bool := fun t => decide (deg t % 2 = 1)
  have hodd_iff : ∀ t : Fin (L + 1), odd t = true ↔ Odd (deg t) := fun t => by
    simp only [odd, decide_eq_true_eq, Nat.odd_iff]
  let o : ℕ := TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) P
  rw [bulkProdOrd_def, map_zsmul, LinearEquiv.apply_symm_apply]
  change ((-1 : ℤ) ^ (if odd i then o else 0)) •
      ((descendantBulkCoefficient odd P (fun word =>
        cor d 0 (bas i :: (gradedSign (fun r => Odd r ∧ Odd o) (bas j) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑bas)))) (bas k)) = _
  have heval : (descendantBulkCoefficient odd P (fun word =>
        cor d 0 (bas i :: (gradedSign (fun r => Odd r ∧ Odd o) (bas j) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑bas)))) (bas k) =
      descendantBulkCoefficient odd P (fun word =>
        cor d 0 (bas i :: (gradedSign (fun r => Odd r ∧ Odd o) (bas j) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑bas)) (bas k)) :=
    descendantBulkCoefficient_map
      ((LinearMap.applyₗ' ℂ (bas k)).restrictScalars ℚ) odd P _
  rw [heval]
  by_cases hPodd : ∀ t, Odd (deg t) → P t ≤ 1
  · rw [ite_eq_left hPodd]
    have hnot : ¬ ∃ t ∈ P.support, odd t = true ∧ 1 < P t := by
      rintro ⟨t, _, ht, hgt⟩
      exact absurd (hPodd t ((hodd_iff t).mp ht)) (not_le.mpr hgt)
    rw [descendantBulkCoefficient.eq_def]
    dsimp only
    rw [ite_eq_right hnot]
    rw [bulkCorrelatorCoefficient.eq_def]
    dsimp only
    rw [bulkCoefficient.eq_def]
    let letters : List (Fin (L + 1)) := P.toMultiset.toList
    let m : ℕ := ∑ t, P t
    have hlen : letters.length = m := by
      dsimp only [letters, m]
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact Finsupp.sum_fintype P (fun _ n => n) (fun _ => rfl)
    have hcountP : letters.countP odd = o := by
      dsimp only [letters, o]
      rw [TauCeti.oddDegree_apply, ← Multiset.coe_countP, Multiset.coe_toList,
        Finsupp.toMultiset_apply, Finsupp.sum, Finsupp.sum]
      have hms : ∀ (s : Finset (Fin (L + 1))),
          Multiset.countP (fun t => odd t = true) (∑ t ∈ s, P t • ({t} : Multiset (Fin (L + 1)))) =
            ∑ t ∈ s, if (if odd t = true then (1 : ZMod 2) else 0) = 1 then P t else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.countP_add, ih,
            Multiset.countP_nsmul]
          congr 1
          have hsing : Multiset.countP (fun t => odd t = true) {a} = if odd a = true then 1 else 0 := by
            rw [← Multiset.coe_singleton, Multiset.coe_countP]; simp
          rw [hsing]
          by_cases hta : odd a = true
          · simp [hta]
          · simp [hta]
      exact hms P.support
    have heCoh_eq : eCoh = complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) := by
      dsimp only [eCoh]
      rw [complexBettiToTauCeti.eq_def]
      refine congrArg DirectSum.congrLinearEquiv (funext fun r => ?_)
      rw [complexBettiCompare.eq_def]
      rfl
    obtain ⟨hins, hhom, -⟩ :=
      structureConstantSpecializationLeaf1_insertion_and_unit Y L φ deg hφ hunit
    have hbas_ins : ∀ t : Fin (L + 1), bas t = bulkCorrelatorInsertion Y φ t := fun t => by
      dsimp only [bas]
      rw [Module.Basis.map_apply, heCoh_eq, hins t]
    have hbas_hom : ∀ t : Fin (L + 1),
        ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
          bas t = DirectSum.of (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) c := fun t => by
      dsimp only [bas]
      rw [Module.Basis.map_apply, heCoh_eq]
      exact hhom t
    choose c hc using hbas_hom
    have hgrad_j : (gradedSign (fun r => Odd r ∧ Odd o) (bas j) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) =
        ((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) • bas j := by
      rw [hc j]
      by_cases hj : Odd (deg j) ∧ Odd o
      · rw [ite_eq_left hj, pow_one, neg_one_smul]
        exact gradedSign_of_pos
          (F := fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
          (fun r => Odd r ∧ Odd o) hj (c j)
      · rw [ite_eq_right hj, pow_zero, one_smul]
        exact gradedSign_of_zero
          (F := fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
          (fun r => Odd r ∧ Odd o) hj (c j)
    -- Evaluate each term for `ℓ` with `bulkProfile ℓ = P`.
    have hterm_eq : ∀ (ℓ : Fin m → Fin (L + 1)), bulkProfile ℓ = P →
        ((-1 : ℤ) ^ (if odd i then o else 0)) •
          (((letters.length.factorial : ℚ)⁻¹) •
            ((-1 : ℚ) ^ (letters.countP odd * (letters.countP odd - 1) / 2 +
              ((List.ofFn ℓ).tails.map fun tail =>
                match tail with
                | [] => 0
                | a :: rest => if odd a then
                    rest.countP (fun b => odd b && decide (b < a)) else 0).sum) •
              cor d 0 (bas i :: (gradedSign (fun r => Odd r ∧ Odd o) (bas j) :
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
                (List.ofFn ℓ).map (⇑bas)) (bas k))) =
        ((((-1 : ℤˣ) ^ (∑ a : Fin m, deg (ℓ a) *
            (deg i + deg j + deg k + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b))) : ℤˣ) : ℤ) : ℂ) *
          (bulkKoszulSign (fun t => (deg t : ℤ)) ℓ : ℂ) *
          numericalPrimaryCorrelator Y (3 + m) d
            (Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
              bulkCorrelatorInsertion Y φ k] (fun a => bulkCorrelatorInsertion Y φ (ℓ a))) /
          (m.factorial : ℂ) := by
      intro ℓ hprof
      have ho_eq : (Finset.univ.filter fun a : Fin m => Odd (deg (ℓ a))).card = o := by
        rw [← hcountP]
        have hperm : (List.ofFn ℓ).Perm letters := by
          rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
          ext t
          rw [Multiset.coe_count, List.count_ofFn, Finsupp.count_toMultiset]
          simpa [bulkProfile] using congrFun hprof t
        rw [← hperm.countP_eq, Finset.card_filter]
        have hcp : ∀ (n : ℕ) (f : Fin n → Fin (L + 1)),
            (List.ofFn f).countP odd = ∑ a : Fin n, if Odd (deg (f a)) then 1 else 0 := by
          intro n
          induction n with
          | zero => intro f; simp
          | succ n ihn =>
            intro f
            rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ihn (fun i => f i.succ)]
            by_cases hf : Odd (deg (f 0))
            · simp [hf, (hodd_iff (f 0)).mpr hf, Nat.add_comm]
            · have hf' : odd (f 0) = false := by
                cases h : odd (f 0)
                · rfl
                · exact absurd ((hodd_iff (f 0)).mp h) hf
              simp [hf, hf']
        exact (hcp m ℓ).symm
      -- Evaluate `cor d 0` as a numerical primary correlator.
      let xs : Fin (2 + m) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
        Fin.append ![bas i, bas j] (bas ∘ ℓ)
      have hxs0 : xs ⟨0, by omega⟩ = bas i := by
        have h0 : (⟨0, by omega⟩ : Fin (2 + m)) = Fin.castAdd m ⟨0, by omega⟩ := Fin.ext rfl
        dsimp only [xs]; rw [h0, Fin.append_left]; rfl
      have hxs1 : xs ⟨1, by omega⟩ = bas j := by
        have h1 : (⟨1, by omega⟩ : Fin (2 + m)) = Fin.castAdd m ⟨1, by omega⟩ := Fin.ext rfl
        dsimp only [xs]; rw [h1, Fin.append_left]; rfl
      have hcor_smul : cor d 0 (bas i :: (gradedSign (fun r => Odd r ∧ Odd o) (bas j) :
            OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
            (List.ofFn ℓ).map (⇑bas)) (bas k) =
          ((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) *
            numericalPrimaryCorrelator Y (2 + m + 1) d (Fin.snoc xs (bas k)) := by
        rw [hgrad_j]
        obtain ⟨M, hM⟩ := hIn.2.1 d 0 (2 + m)
        let xs' : Fin (2 + m) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
          Function.update xs ⟨1, by omega⟩
            (((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) • bas j)
        have hlist_xs' : bas i :: (((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) • bas j) ::
            (List.ofFn ℓ).map (⇑bas) = List.ofFn xs' := by
          apply List.ext_getElem (by simp [xs']; omega)
          intro a ha1 ha2
          have ha2' : a < 2 + m := by simpa [List.length_ofFn] using ha2
          rw [List.getElem_ofFn]
          match a with
          | 0 =>
            simp only [List.getElem_cons_zero, xs']
            rw [Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h)]
            exact hxs0.symm
          | 1 =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, xs']
            exact (Function.update_self (⟨1, by omega⟩ : Fin (2 + m)) _ xs).symm
          | a + 2 =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn, xs']
            rw [Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h)]
            have hcast : (⟨a + 2, ha2'⟩ : Fin (2 + m)) = Fin.natAdd 2 ⟨a, by omega⟩ :=
              Fin.ext (by simp; omega)
            dsimp only [xs]; rw [hcast, Fin.append_right]; rfl
        rw [hlist_xs', ← hM xs']
        have hup : xs' = Function.update xs ⟨1, by omega⟩
            (((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) • xs ⟨1, by omega⟩) := by
          dsimp only [xs']; rw [hxs1]
        rw [hup, M.map_update_smul, Function.update_eq_self, RingHom.id_apply,
          LinearMap.smul_apply, smul_eq_mul, hM xs,
          ordinaryCorrelator_zero_eq_numericalPrimaryCorrelator Y B cor hIn d (2 + m) xs (bas k)]
      -- Permute `Fin.snoc xs (bas k)` to `Fin.append ![bas i, bas j, bas k] (bas ∘ ℓ)`.
      have h3m : 2 + m + 1 = 3 + m := by omega
      let idx : Fin (3 + m) → Fin (L + 1) := Fin.append ![i, j, k] ℓ
      obtain ⟨σ, hσ0, hσ1, hσt, hσlast, hσ_sign⟩ :=
        bulkKoszulSign_snoc_to_third m (deg i) (deg j) (deg k) (fun t => deg (ℓ t))
      have hdAll_eq : (fun a : Fin (3 + m) => ((Fin.append ![deg i, deg j, deg k]
          (fun t => deg (ℓ t)) a : ℕ) : ℤ)) = fun a => (deg (idx a) : ℤ) := by
        funext a
        refine Fin.addCases ?_ ?_ a
        · intro u; fin_cases u <;> simp [idx, Fin.append_left]
        · intro u; simp [idx, Fin.append_right]
      rw [hdAll_eq, ho_eq] at hσ_sign
      have hcast_cor : numericalPrimaryCorrelator Y (2 + m + 1) d (Fin.snoc xs (bas k)) =
          numericalPrimaryCorrelator Y (3 + m) d
            (fun a => DirectSum.of _ (deg (idx (σ a))) (c (idx (σ a)))) := by
        have htuple : ∀ a : Fin (3 + m),
            (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
                xs (bas k)) (Fin.cast h3m.symm a) =
              DirectSum.of _ (deg (idx (σ a))) (c (idx (σ a))) := by
          intro a
          have ha_lt : a.val < 3 + m := a.isLt
          rw [← hc (idx (σ a))]
          by_cases h0 : a.val = 0
          · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext h0
            have ha0 : Fin.cast h3m.symm a = Fin.castSucc ⟨0, by omega⟩ := Fin.ext h0
            rw [ha0, Fin.snoc_castSucc, ha_eq, hσ0, hxs0]
            dsimp only [idx]; rw [Fin.append_left]; rfl
          · by_cases h1 : a.val = 1
            · have ha_eq : a = ⟨1, by omega⟩ := Fin.ext h1
              have ha1 : Fin.cast h3m.symm a = Fin.castSucc ⟨1, by omega⟩ := Fin.ext h1
              rw [ha1, Fin.snoc_castSucc, ha_eq, hσ1, hxs1]
              dsimp only [idx]; rw [Fin.append_left]; rfl
            · by_cases hm : a.val < 2 + m
              · have ha_eq : a = ⟨(⟨a.val - 2, by omega⟩ : Fin m).val + 2, by dsimp; omega⟩ :=
                  Fin.ext (by simp; omega)
                have hσa : σ a = Fin.natAdd 3 ⟨a.val - 2, by omega⟩ := by
                  rw [← hσt ⟨a.val - 2, by omega⟩]
                  exact congrArg σ ha_eq
                have ha : Fin.cast h3m.symm a = Fin.castSucc (Fin.natAdd 2 ⟨a.val - 2, by omega⟩) :=
                  Fin.ext (by simp; omega)
                rw [ha, Fin.snoc_castSucc, hσa]
                dsimp only [xs, idx]; rw [Fin.append_right, Fin.append_right]; rfl
              · have ha_eq : a = ⟨2 + m, by omega⟩ := Fin.ext (by dsimp; omega)
                have ha : Fin.cast h3m.symm a = Fin.last (2 + m) := Fin.ext (by simp; omega)
                rw [ha, Fin.snoc_last, ha_eq, hσlast]
                dsimp only [idx]; rw [Fin.append_left]; rfl
        have hrew : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂)
            (v₁ : Fin n₁ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
            (v₂ : Fin n₂ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
            (∀ a : Fin n₂, v₁ (Fin.cast h.symm a) = v₂ a) →
            numericalPrimaryCorrelator Y n₁ d v₁ = numericalPrimaryCorrelator Y n₂ d v₂ := by
          intro n₁ n₂ h v₁ v₂ hv
          subst h; congr 1; funext a; exact hv a
        exact hrew h3m _ _ htuple
      have hperm_cor := numericalPrimaryCorrelator_perm_homogeneous Y (3 + m) d σ
        (fun a => deg (idx a)) (fun a => c (idx a))
      have hidx_tuple : (fun a : Fin (3 + m) => DirectSum.of _ (deg (idx a)) (c (idx a))) =
          Fin.append ![bulkCorrelatorInsertion Y φ i, bulkCorrelatorInsertion Y φ j,
            bulkCorrelatorInsertion Y φ k] (fun a => bulkCorrelatorInsertion Y φ (ℓ a)) := by
        funext a
        rw [← hc (idx a), hbas_ins (idx a)]
        refine Fin.addCases ?_ ?_ a
        · intro u; fin_cases u <;> simp [idx, Fin.append_left]
        · intro u; simp [idx, Fin.append_right]
      have htails_eq : ((List.ofFn ℓ).tails.map fun tail =>
            match tail with
            | [] => 0
            | a :: rest => if odd a then
                rest.countP (fun b => odd b && decide (b < a)) else 0).sum =
          ∑ a : Fin m, ∑ b : Fin m,
            if a < b ∧ odd (ℓ a) = true ∧ odd (ℓ b) = true ∧ ℓ b < ℓ a then 1 else 0 := by
        convert list_ofFn_tails_inversions odd m ℓ
        rename_i tail
        cases tail with
        | nil => rfl
        | cons a rest => congr 1
      rw [hcor_smul, hcast_cor, hperm_cor, hidx_tuple, hσ_sign, hlen, hcountP, htails_eq]
      rw [zsmul_eq_mul, Rat.smul_def, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
        Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      rw [bulkKoszulSign.eq_def]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      have hinv_cast : (∑ a : Fin m, ∑ b : Fin m,
          if a < b ∧ Odd ((deg (ℓ a) : ℤ)) ∧ Odd ((deg (ℓ b) : ℤ)) ∧ ℓ b < ℓ a then 1 else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if a < b ∧ odd (ℓ a) = true ∧ odd (ℓ b) = true ∧ ℓ b < ℓ a then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp [Int.odd_natCast, hodd_iff]
      have hsign_eq :
          ((-1 : ℂ) ^ (if odd i then o else 0)) *
            ((-1 : ℂ) ^ (o * (o - 1) / 2 +
              ∑ a : Fin m, ∑ b : Fin m,
                if a < b ∧ odd (ℓ a) = true ∧ odd (ℓ b) = true ∧ ℓ b < ℓ a then 1 else 0) *
              ((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0) *
                ((-1 : ℂ) ^ (if Odd (deg k) then o else 0)))) =
          ((-1 : ℂ) ^ (∑ a : Fin m, deg (ℓ a) *
              (deg i + deg j + deg k + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b)))) *
            ((-1 : ℂ) ^ (∑ a : Fin m, ∑ b : Fin m,
              if a < b ∧ Odd ((deg (ℓ a) : ℤ)) ∧ Odd ((deg (ℓ b) : ℤ)) ∧ ℓ b < ℓ a
              then 1 else 0)) := by
        rw [hinv_cast]
        simp only [← pow_add]
        have hmod : ∀ A B : ℕ, (A : ZMod 2) = (B : ZMod 2) → (-1 : ℂ) ^ A = (-1 : ℂ) ^ B := by
          intro A B hAB
          have hpar : A % 2 = B % 2 := by
            have := congrArg ZMod.val hAB
            simpa [ZMod.val_natCast] using this
          rw [neg_one_pow_eq_pow_mod_two A, neg_one_pow_eq_pow_mod_two B, hpar]
        apply hmod
        have hlin : ((∑ a : Fin m, deg (ℓ a) *
            (deg i + deg j + deg k + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b)) : ℕ) : ZMod 2) =
            (o : ZMod 2) * ((deg i : ZMod 2) + (deg j : ZMod 2) + (deg k : ZMod 2)) +
              ((o * (o - 1) / 2 : ℕ) : ZMod 2) := by
          have hdist : (∑ a : Fin m, deg (ℓ a) *
              (deg i + deg j + deg k + ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b))) =
            (∑ a : Fin m, deg (ℓ a)) * (deg i + deg j + deg k) +
              ∑ a : Fin m, deg (ℓ a) * ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hdist, Nat.cast_add, Nat.cast_mul, sum_deg_lt_mod_two m (fun a => deg (ℓ a)), ho_eq]
          congr 1
          have hsum_mod : ((∑ a : Fin m, deg (ℓ a) : ℕ) : ZMod 2) = (o : ZMod 2) := by
            rw [← ho_eq, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : Odd (deg (ℓ a))
            · rw [ite_eq_left ha, Nat.cast_one, (ZMod.natCast_eq_one_iff_odd).mpr ha]
            · rw [ite_eq_right ha, Nat.cast_zero,
                (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp ha)]
          rw [hsum_mod, Nat.cast_add, Nat.cast_add]
        have hi_mod : ((if odd i then o else 0 : ℕ) : ZMod 2) = (o : ZMod 2) * (deg i : ZMod 2) := by
          by_cases hi : Odd (deg i)
          · rw [ite_eq_left ((hodd_iff i).mpr hi), (ZMod.natCast_eq_one_iff_odd).mpr hi, mul_one]
          · have hi' : odd i ≠ true := fun h => hi ((hodd_iff i).mp h)
            rw [ite_eq_right hi', Nat.cast_zero,
              (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp hi), mul_zero]
        have hj_mod : ((if Odd (deg j) ∧ Odd o then 1 else 0 : ℕ) : ZMod 2) =
            (o : ZMod 2) * (deg j : ZMod 2) := by
          by_cases hj : Odd (deg j) <;> by_cases ho : Odd o
          · simp [hj, ho, (ZMod.natCast_eq_one_iff_odd).mpr hj,
              (ZMod.natCast_eq_one_iff_odd).mpr ho]
          · simp [hj, ho, (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp ho)]
          · simp [hj, ho, (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp hj)]
          · simp [hj, ho, (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp hj)]
        have hk_mod : ((if Odd (deg k) then o else 0 : ℕ) : ZMod 2) = (o : ZMod 2) * (deg k : ZMod 2) := by
          by_cases hk : Odd (deg k)
          · rw [ite_eq_left hk, (ZMod.natCast_eq_one_iff_odd).mpr hk, mul_one]
          · rw [ite_eq_right hk, Nat.cast_zero,
              (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp hk), mul_zero]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
          hlin, hi_mod, hj_mod, hk_mod]
        ring
      calc ((-1 : ℂ) ^ (if odd i then o else 0)) *
              ((m.factorial : ℂ)⁻¹ *
                ((-1 : ℂ) ^ (o * (o - 1) / 2 +
                  ∑ a : Fin m, ∑ b : Fin m,
                    if a < b ∧ odd (ℓ a) = true ∧ odd (ℓ b) = true ∧ ℓ b < ℓ a then 1 else 0) *
                  (((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) *
                    (((-1 : ℂ) ^ (if Odd (deg k) then o else 0)) *
                      numericalPrimaryCorrelator Y (3 + m) d _))))
          = (((-1 : ℂ) ^ (if odd i then o else 0)) *
              ((-1 : ℂ) ^ (o * (o - 1) / 2 +
                ∑ a : Fin m, ∑ b : Fin m,
                  if a < b ∧ odd (ℓ a) = true ∧ odd (ℓ b) = true ∧ ℓ b < ℓ a then 1 else 0) *
                (((-1 : ℂ) ^ (if Odd (deg j) ∧ Odd o then 1 else 0)) *
                  ((-1 : ℂ) ^ (if Odd (deg k) then o else 0))))) *
              numericalPrimaryCorrelator Y (3 + m) d _ / (m.factorial : ℂ) := by ring
        _ = _ := by rw [hsign_eq]
    -- Push scalars inside the sum and apply `Finset.sum_bij`.
    rw [Finset.smul_sum, Finset.smul_sum]
    symm
    refine Finset.sum_bij (fun (ℓ : Fin m → Fin (L + 1)) _ => List.ofFn ℓ) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      have hprof : bulkProfile ℓ = P := (Finset.mem_filter.mp hℓ).2
      rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.coe_toList]
      ext t
      rw [Multiset.coe_count, List.count_ofFn, Finsupp.count_toMultiset]
      simpa [bulkProfile] using congrFun hprof t
    · intro ℓ₁ _ ℓ₂ _ heq
      exact List.ofFn_injective heq
    · intro word hword
      rw [List.mem_toFinset, List.mem_permutations] at hword
      have hwlen : word.length = m := hword.length_eq.trans hlen
      refine ⟨fun a : Fin m => word.get (Fin.cast hwlen.symm a), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext t
        have hcnt := hword.count_eq (a := t)
        have hmult : letters.count t = P t := by
          dsimp only [letters]
          rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
        rw [hmult] at hcnt
        rw [← hcnt]
        dsimp only [bulkProfile]
        rw [← List.count_ofFn]
        congr 1
        apply List.ext_getElem (by simp [hwlen]; rfl)
        intro a ha1 ha2
        simp [List.getElem_ofFn]
      · apply List.ext_getElem (by simp [hwlen])
        intro a ha1 ha2
        simp [List.getElem_ofFn]
    · intro ℓ hℓ
      convert (hterm_eq ℓ (Finset.mem_filter.mp hℓ).2).symm
      rename_i tail
      cases tail with
      | nil => rfl
      | cons a rest => congr 1
  · rw [ite_eq_right hPodd]
    have hex : ∃ t ∈ P.support, odd t = true ∧ 1 < P t := by
      push Not at hPodd
      obtain ⟨t, ht, hgt⟩ := hPodd
      exact ⟨t, Finsupp.mem_support_iff.mpr (by omega), (hodd_iff t).mpr ht, hgt⟩
    rw [descendantBulkCoefficient.eq_def]
    dsimp only
    rw [ite_eq_left hex, smul_zero]

/-- `bulkProdOrd` on two basis elements expands in the dual basis with coefficients given by
`bulkCorrelatorCoefficient` (zero when an odd basis element repeats in `P`). -/
theorem bulkProdOrd_eq_sum_bulkCorrelatorCoefficient
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i j : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.structureMap)
    (P : Fin (L + 1) →₀ ℕ) :
    let eCoh := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let bas := (quantumPoincareBasis Y φ).1.map eCoh
    bulkProdOrd Y bas (fun t => decide (deg t % 2 = 1)) B cor
        (bas i) (decide (deg i % 2 = 1)) (bas j) d P =
      ∑ k : Fin (L + 1),
        (if ∀ t, Odd (deg t) → P t ≤ 1 then
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k d P
        else 0) • eCoh ((quantumPoincareBasis Y φ).2.1 k) := by
  intro eCoh bas
  apply B.injective
  change (B _ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ) = B _
  refine bas.ext fun k => ?_
  rw [bulkProdOrd_pairing_eq_bulkCorrelatorCoefficient Y φ deg hφ hunit B cor hIn i j k d P]
  rw [map_sum, LinearMap.sum_apply]
  symm
  rw [Finset.sum_eq_single k]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hpair : B (eCoh ((quantumPoincareBasis Y φ).2.1 k)) (bas k) = 1 := by
      dsimp only [bas]
      rw [Module.Basis.map_apply,
        ordinaryFundamentalSolution_pairing_eq_quantumPoincare Y φ B cor hIn,
        (quantumPoincareBasis_nondegenerate_dual Y φ).2 k k, ite_eq_left rfl]
    rw [hpair, mul_one]
  · intro r _ hr
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hpair : B (eCoh ((quantumPoincareBasis Y φ).2.1 r)) (bas k) = 0 := by
      dsimp only [bas]
      rw [Module.Basis.map_apply,
        ordinaryFundamentalSolution_pairing_eq_quantumPoincare Y φ B cor hIn,
        (quantumPoincareBasis_nondegenerate_dual Y φ).2 r k, ite_eq_right (Ne.symm hr)]
    rw [hpair, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- `bulkProdOrd` vanishes whenever the bulk monomial `P` contains the unit class `0`. -/
theorem bulkProdOrd_eq_zero_of_unit
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i j : Fin (L + 1)) (d : effectiveNumericalCurveClasses Y.structureMap)
    (P : Fin (L + 1) →₀ ℕ) (hP0 : 0 < P 0) :
    let eCoh := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let bas := (quantumPoincareBasis Y φ).1.map eCoh
    bulkProdOrd Y bas (fun t => decide (deg t % 2 = 1)) B cor
        (bas i) (decide (deg i % 2 = 1)) (bas j) d P = 0 := by
  intro eCoh bas
  rw [bulkProdOrd_eq_sum_bulkCorrelatorCoefficient Y φ deg hφ hunit B cor hIn i j d P]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hPodd : ∀ t, Odd (deg t) → P t ≤ 1
  · rw [ite_eq_left hPodd,
      bulkCorrelatorCoefficient_unit_vanishing Y L φ deg hφ hunit i j k d P hP0, zero_smul]
  · rw [ite_eq_right hPodd, zero_smul]

end HodgeAtoms
