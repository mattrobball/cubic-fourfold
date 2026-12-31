module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Monoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.degreewise_completion_separately_continuous_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.bulk_weight_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open CategoryTheory
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]

/-- The finite set of positive bulk indices that occur in the finite support of any of the
master coordinate functions `coords i`, after pulling back along `enum`. -/
noncomputable def masterBulkSupport {J K : Type} [Fintype K]
    (enum : {n : ℕ // 0 < n} ≃ J) (coords : K → (J →₀ ℂ)) :
    Finset {n : ℕ // 0 < n} := by
  classical
  exact Finset.univ.biUnion fun i : K => (coords i).support.image enum.symm

/-- Membership in `masterBulkSupport`: exactly the indices where some coordinate is nonzero. -/
theorem mem_masterBulkSupport_iff {J K : Type} [Fintype K]
    (enum : {n : ℕ // 0 < n} ≃ J) (coords : K → (J →₀ ℂ))
    (a : {n : ℕ // 0 < n}) :
    a ∈ masterBulkSupport enum coords ↔ ∃ i : K, coords i (enum a) ≠ 0 := by
  classical
  unfold masterBulkSupport
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, x, hx, hxa⟩
    refine ⟨i, ?_⟩
    have hxa' : x = enum a := by simpa using congrArg enum hxa
    rw [← hxa']
    exact Finsupp.mem_support_iff.mp hx
  · rintro ⟨i, hi⟩
    exact ⟨i, enum a, Finsupp.mem_support_iff.mpr hi, by simp⟩

/-- The bulk generator of any index outside the finite master support is killed by the
substitution `σ`. -/
theorem sigma_masterBulkSupport_eq_zero
    {J K : Type} [Fintype K] (enum : {n : ℕ // 0 < n} ≃ J)
    (coords : K → (J →₀ ℂ)) {R Rτ : Type} [Ring R] [Ring Rτ] [Algebra ℂ Rτ]
    (bR : {n : ℕ // 0 < n} → R) (σ : R →+* Rτ)
    (v : K → Rτ) (hσ : ∀ a, σ (bR a) = ∑ i : K, coords i (enum a) • v i)
    {a : {n : ℕ // 0 < n}} (ha : a ∉ masterBulkSupport enum coords) :
    σ (bR a) = 0 := by
  rw [hσ a]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : coords i (enum a) = 0 := by
    by_contra hne
    exact ha ((mem_masterBulkSupport_iff enum coords a).mpr ⟨i, hne⟩)
  rw [hzero, zero_smul]

/-- The canonical system of Laurent cone-and-bulk operators on the degreewise completion of a
cone-bulk graded completion package, with the canonical generators and filtration topology. -/
noncomputable def canonicalLaurentConeBulkOperators
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {n : ℕ // 0 < n} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      C inferInstance degC wt hwt d) :
    let R : AlgCat.{0} ℂ := degreewiseBulkCoordinateCompletion data.quotData
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    LaurentConeBulkOperators R C d
      (laurentConeBulkGenerators degA laur C degC wt d data).1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
      (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let R : AlgCat.{0} ℂ := degreewiseBulkCoordinateCompletion data.quotData
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  choose τ z a Q b hcoord hne using
    laurentConeBulkOperators_nonempty degA hdegA laur hlaur C degC wt hwt d data hdata R rfl
  let ops := Classical.choice hne
  rcases hcoord with ⟨hR, hτ, hz, ha, hQ, hb⟩
  have hτ' : τ = degreewiseCompletionTopology data.quotData := eq_of_heq hτ
  have hz' : z = (laurentConeBulkGenerators degA laur C degC wt d data).1 := eq_of_heq hz
  have ha' : a = (laurentConeBulkGenerators degA laur C degC wt d data).2.1 := eq_of_heq ha
  have hQ' : Q = (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 := eq_of_heq hQ
  have hb' : b = (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 := eq_of_heq hb
  subst hτ'
  subst hz'
  subst ha'
  subst hQ'
  subst hb'
  exact ops

/-- The parity involution of any Laurent cone-and-bulk completion is an involution whose
eigenspaces supercommute, and multiplication by a homogeneous element shifts the parity twist
of left/right multiplication accordingly. -/
theorem parity_supercommute
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) :
    (∀ {x y : T} {p q : ZMod 2},
      ops.parity x = (-1 : ℂ) ^ p.val • x →
      ops.parity y = (-1 : ℂ) ^ q.val • y →
      x * y = (-1 : ℂ) ^ (p.val * q.val) • (y * x)) ∧
    (∀ (y B : T) (r m : ℕ),
      ops.parity B = (-1 : ℂ) ^ (r + m) • B →
      B * (if Odd r then ops.parity y else y) =
        (if Odd m then ops.parity y else y) * B) := by
  classical
  obtain ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata, s, cfun, hc_eq,
    hcoords, hs_s, hRef, hParScalar, hZ, hBulk, hCurve⟩ := ops.actual
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let e : T ≃ₐ[ℂ] coneBulkCompletedAlgebra data :=
    (eqToIso (hcoords.1.symm :
      (AlgCat.of ℂ T) = coneBulkCompletedAlgebra data)).toAlgEquiv
  obtain ⟨st, hTwoSided, hActual, hBulkMem⟩ :=
    actualConeBulkSuperGrading_exists data e
  rcases st with ⟨grading, hRing, hSuper, 𝒜, hGraded, F⟩
  letI : GradedRing grading := hRing
  letI : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration.SupercommutativeAlgebra T grading := hSuper
  letI : GradedAlgebra 𝒜 := hGraded
  have hsign_mod (n : ℕ) :
      (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((n : ZMod 2).val) := by
    rw [neg_one_pow_eq_pow_mod_two n, ZMod.val_natCast]
  have hsign_of_eq (mb : BulkIdx[d]) {p : ZMod 2}
      (h : ((mb.2.card : ℕ) : ZMod 2) = p) :
      (-1 : ℂ) ^ mb.2.card = (-1 : ℂ) ^ p.val := by
    have hv : mb.2.card % 2 = p.val := by
      have := congrArg ZMod.val h
      simpa [ZMod.val_natCast] using this
    rw [neg_one_pow_eq_pow_mod_two, hv]
  have hparity_coeff : ∀ (c : C) (mb : BulkIdx[d]) (x : T),
      coneBulkCoefficient data c mb (e (ops.parity x)) =
        (-1 : ℂ) ^ mb.2.card • coneBulkCoefficient data c mb (e x) := by
    intro c mb x
    have h := coneBulkCoefficient_parity degA hdegA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b hcoords ops hcoords.1.symm c mb x
    simpa [e] using h
  have hP_of_mem : ∀ (p : ZMod 2) (x : T),
      x ∈ 𝒜 p → ops.parity x = (-1 : ℂ) ^ p.val • x := by
    intro p x hx
    apply e.injective
    have hdiff : ∀ (c : C) (mb : BulkIdx[d]),
        coneBulkCoefficient data c mb
          (e (ops.parity x) - (-1 : ℂ) ^ p.val • e x) = 0 := by
      intro c mb
      rw [map_sub, map_smul, hparity_coeff c mb x]
      have hzero : ((mb.2.card : ℕ) : ZMod 2) ≠ p →
          coneBulkCoefficient data c mb (e x) = 0 :=
        fun hne => coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hActual hx c mb hne
      by_cases hcard : ((mb.2.card : ℕ) : ZMod 2) = p
      · rw [hsign_of_eq mb hcard, sub_self]
      · rw [hzero hcard, smul_zero, smul_zero, sub_self]
    have h0 := coneBulkCoefficient_separation data _ hdiff
    have h1 : e (ops.parity x) = (-1 : ℂ) ^ p.val • e x := sub_eq_zero.mp h0
    rw [map_smul, h1]
  have heigen : ∀ (p : ZMod 2) (x : T),
      x ∈ 𝒜 p ↔ ops.parity x = (-1 : ℂ) ^ p.val • x := by
    intro p x
    constructor
    · exact hP_of_mem p x
    · intro hP
      let x0 : T := ((DirectSum.decompose 𝒜 x 0 : 𝒜 0) : T)
      let x1 : T := ((DirectSum.decompose 𝒜 x 1 : 𝒜 1) : T)
      have hx0 : x0 ∈ 𝒜 0 := SetLike.coe_mem _
      have hx1 : x1 ∈ 𝒜 1 := SetLike.coe_mem _
      have hv0 : (0 : ZMod 2).val = 0 := by decide
      have hv1 : (1 : ZMod 2).val = 1 := by decide
      have hP0 : ops.parity x0 = x0 := by
        have := hP_of_mem 0 x0 hx0
        simpa using this
      have hP1 : ops.parity x1 = - x1 := by
        have := hP_of_mem 1 x1 hx1
        simpa [hv1] using this
      have hsum_all : x = ∑ i : ZMod 2,
          ((DirectSum.decompose 𝒜 x i : 𝒜 i) : T) := by
        refine (DirectSum.sum_support_decompose 𝒜 x).symm.trans ?_
        rw [Finset.sum_subset (Finset.subset_univ _) ?_]
        intro i _ hi
        rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]
      have hsumZ : (∑ i : ZMod 2,
          ((DirectSum.decompose 𝒜 x i : 𝒜 i) : T)) = x0 + x1 := by
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
        simp [x0, x1]
      have hsum : x0 + x1 = x := (hsum_all.trans hsumZ).symm
      have hPeq : x0 - x1 = (-1 : ℂ) ^ p.val • (x0 + x1) := by
        have h := hP
        rw [← hsum] at h
        rw [map_add, hP0, hP1] at h
        simpa [sub_eq_add_neg] using h
      have hp : p = 0 ∨ p = 1 := by
        have hall : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
        exact hall p
      rcases hp with rfl | rfl
      · have hxy : x0 - x1 = x0 + x1 := by simpa using hPeq
        have hneg : x1 = -x1 := by
          have h' : x0 + (-x1) = x0 + x1 := by simpa [sub_eq_add_neg] using hxy
          exact (add_left_cancel h').symm
        have h2 : x1 + x1 = 0 := by
          nth_rewrite 1 [hneg]
          exact neg_add_cancel x1
        have hx1zero : x1 = 0 := by
          have hsm : (2 : ℂ) • x1 = 0 := by
            rw [two_smul]
            exact h2
          exact (smul_eq_zero.mp hsm).resolve_left two_ne_zero
        have hx : x = x0 := by
          rw [← hsum, hx1zero, add_zero]
        rw [hx]
        exact hx0
      · have hxy : x0 - x1 = -(x0 + x1) := by
          have h := hPeq
          rw [hv1] at h
          simpa only [pow_one, neg_one_smul] using h
        have hneg : x0 = -x0 := by
          have h' : x0 + (-x1) = (-x0) + (-x1) := by
            calc x0 + (-x1) = x0 - x1 := by abel
              _ = -(x0 + x1) := hxy
              _ = (-x0) + (-x1) := by abel
          exact add_right_cancel h' 
        have h2 : x0 + x0 = 0 := by
          nth_rewrite 1 [hneg]
          exact neg_add_cancel x0
        have hx0zero : x0 = 0 := by
          have hsm : (2 : ℂ) • x0 = 0 := by
            rw [two_smul]
            exact h2
          exact (smul_eq_zero.mp hsm).resolve_left two_ne_zero
        have hx : x = x1 := by
          rw [← hsum, hx0zero, zero_add]
        rw [hx]
        exact hx1
  have hsuper : ∀ {x y : T} {p q : ZMod 2},
      ops.parity x = (-1 : ℂ) ^ p.val • x →
      ops.parity y = (-1 : ℂ) ^ q.val • y →
      x * y = (-1 : ℂ) ^ (p.val * q.val) • (y * x) := by
    intro x y p q hx hy
    have hxmem : x ∈ 𝒜 p := (heigen p x).mpr hx
    have hymem : y ∈ 𝒜 q := (heigen q y).mpr hy
    have h := IsActualConeBulkStructure.supercommute data e grading 𝒜 F hActual p q x y hxmem hymem
    have hneg : (-1 : T) = algebraMap ℂ T (-1) := by simp
    calc x * y = (-1 : T) ^ (p.val * q.val) * (y * x) := h
      _ = (-1 : ℂ) ^ (p.val * q.val) • (y * x) := by
        rw [hneg, ← map_pow, Algebra.smul_def]
  refine ⟨hsuper, ?_⟩
  intro y B r m hB
  let pB : ZMod 2 := (r + m : ZMod 2)
  have hB' : ops.parity B = (-1 : ℂ) ^ pB.val • B := by
    dsimp only [pB]
    rw [hB, ← Nat.cast_add, hsign_mod (r + m)]
  let y0 : T := ((DirectSum.decompose 𝒜 y 0 : 𝒜 0) : T)
  let y1 : T := ((DirectSum.decompose 𝒜 y 1 : 𝒜 1) : T)
  have hy0 : y0 ∈ 𝒜 0 := SetLike.coe_mem _
  have hy1 : y1 ∈ 𝒜 1 := SetLike.coe_mem _
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hy0eig : ops.parity y0 = (-1 : ℂ) ^ (0 : ZMod 2).val • y0 := by
    have := hP_of_mem 0 y0 hy0
    simpa using this
  have hy1eig : ops.parity y1 = (-1 : ℂ) ^ (1 : ZMod 2).val • y1 := by
    have := hP_of_mem 1 y1 hy1
    simpa [hv1] using this
  have hy_sum_all : y = ∑ i : ZMod 2,
      ((DirectSum.decompose 𝒜 y i : 𝒜 i) : T) := by
    refine (DirectSum.sum_support_decompose 𝒜 y).symm.trans ?_
    rw [Finset.sum_subset (Finset.subset_univ _) ?_]
    intro i _ hi
    rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero]
  have hy_sumZ : (∑ i : ZMod 2,
      ((DirectSum.decompose 𝒜 y i : 𝒜 i) : T)) = y0 + y1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp [y0, y1]
  have hy_sum : y0 + y1 = y := (hy_sum_all.trans hy_sumZ).symm
  have hy_P : ops.parity y = y0 - y1 := by
    rw [← hy_sum, map_add, hy0eig, hy1eig]
    rw [hv0, hv1]
    simp [sub_eq_add_neg]
  have hBy0 : B * y0 = y0 * B := by
    have h := hsuper (p := pB) (q := 0) hB' hy0eig
    simpa using h
  have hBy1 : B * y1 = (-1 : ℂ) ^ (r + m) • (y1 * B) := by
    have h := hsuper (p := pB) (q := 1) hB' hy1eig
    have hsign : (-1 : ℂ) ^ (pB.val * (1 : ZMod 2).val) = (-1 : ℂ) ^ (r + m) := by
      rw [hv1, mul_one]
      dsimp only [pB]
      rw [← Nat.cast_add]
      exact (hsign_mod (r + m)).symm
    simpa [hsign] using h
  have hlin : ∀ k : ℕ, (if Odd k then ops.parity y else y) =
      y0 + (if Odd k then (-1 : ℂ) else 1) • y1 := by
    intro k
    by_cases hk : Odd k
    · rw [if_pos hk, hy_P, if_pos hk, neg_one_smul]
      abel
    · rw [if_neg hk, ← hy_sum, if_neg hk, one_smul]
  have hcoef : (if Odd r then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (r + m) =
      (if Odd m then (-1 : ℂ) else 1) := by
    by_cases hr : Odd r <;> by_cases hm : Odd m
    · have hrm : Even (r + m) := by
        obtain ⟨a, ha⟩ := hr
        obtain ⟨b, hb⟩ := hm
        exact ⟨a + b + 1, by omega⟩
      simp [hr, hm, Even.neg_one_pow hrm]
    · have hmE : Even m := Nat.not_odd_iff_even.mp hm
      have hrm : Odd (r + m) := by
        obtain ⟨a, ha⟩ := hr
        obtain ⟨b, hb⟩ := hmE
        exact ⟨a + b, by omega⟩
      simp [hr, hm, Odd.neg_one_pow hrm]
    · have hrE : Even r := Nat.not_odd_iff_even.mp hr
      have hrm : Odd (r + m) := by
        obtain ⟨a, ha⟩ := hrE
        obtain ⟨b, hb⟩ := hm
        exact ⟨a + b, by omega⟩
      simp [hr, hm, Odd.neg_one_pow hrm]
    · have hrE : Even r := Nat.not_odd_iff_even.mp hr
      have hmE : Even m := Nat.not_odd_iff_even.mp hm
      have hrm : Even (r + m) := by
        obtain ⟨a, ha⟩ := hrE
        obtain ⟨b, hb⟩ := hmE
        exact ⟨a + b, by omega⟩
      simp [hr, hm, Even.neg_one_pow hrm]
  calc B * (if Odd r then ops.parity y else y)
      = B * (y0 + (if Odd r then (-1 : ℂ) else 1) • y1) := by rw [hlin r]
    _ = B * y0 + (if Odd r then (-1 : ℂ) else 1) • (B * y1) := by
          rw [mul_add, mul_smul_comm]
    _ = y0 * B + (if Odd r then (-1 : ℂ) else 1) • ((-1 : ℂ) ^ (r + m) • (y1 * B)) := by
          rw [hBy0, hBy1]
    _ = y0 * B + (if Odd m then (-1 : ℂ) else 1) • (y1 * B) := by
          rw [smul_smul, hcoef]
    _ = (y0 + (if Odd m then (-1 : ℂ) else 1) • y1) * B := by
          rw [add_mul, smul_mul_assoc]
    _ = (if Odd m then ops.parity y else y) * B := by rw [hlin m]

/-- Finite-sum bulk chain rule for the substitution `σ : R → Rτ`: the bulk derivative in a
master direction of `σ x` is the finite sum over the master support of the chain-rule terms. -/
theorem sigma_bulk_chain_rule
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {n : ℕ // 0 < n} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      C inferInstance degC wt hwt d)
    (K : Type) [Fintype K] (α : K)
    (τIndex : K ↪ {n : ℕ // 0 < n}) (dτ : {n : ℕ // 0 < n} → ℕ)
    {Rτ : Type} [Ring Rτ] [Algebra ℂ Rτ] [TopologicalSpace Rτ]
    (zτ aτ : Rτ) (Qτ : C → Rτ) (bτ : {n : ℕ // 0 < n} → Rτ)
    (opsτ : LaurentConeBulkOperators Rτ C dτ zτ aτ Qτ bτ) :
    let R : AlgCat.{0} ℂ := degreewiseBulkCoordinateCompletion data.quotData
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    let opsR :=
      canonicalLaurentConeBulkOperators degA hdegA laur hlaur C degC wt hwt d data hdata
    ∀ (S : Finset {n : ℕ // 0 < n})
      (σ : (degreewiseBulkCoordinateCompletion data.quotData : Type) →ₐ[ℂ] Rτ)
      (sτ : laur.1 → Rτ),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData) _ σ →
      (∀ f : laur.1,
        σ (laurentConeBulkScalar degA laur C degC wt d data f) = sτ f) →
      (∀ c : C,
        σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) = Qτ c) →
      (∀ n ∉ S,
        σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 n) = 0) →
      (∀ x : (degreewiseBulkCoordinateCompletion data.quotData : Type),
        σ (opsR.parity x) = opsτ.parity (σ x)) →
      (∀ f : laur.1, opsτ.bulkDerivative (τIndex α) (sτ f) = 0) →
      ∀ x : (degreewiseBulkCoordinateCompletion data.quotData : Type),
        opsτ.bulkDerivative (τIndex α) (σ x) =
          ∑ n ∈ S,
            opsτ.bulkDerivative (τIndex α)
              (σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 n)) *
            σ (opsR.bulkDerivative n x) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let R : Type := (degreewiseBulkCoordinateCompletion data.quotData : Type)
  letI : TopologicalSpace R := degreewiseCompletionTopology data.quotData
  let Gens := laurentConeBulkGenerators degA laur C degC wt d data
  let bR : {n : ℕ // 0 < n} → R := Gens.2.2.2
  let QR : C → R := Gens.2.2.1
  let sR : laur.1 → R := laurentConeBulkScalar degA laur C degC wt d data
  let opsR :=
    canonicalLaurentConeBulkOperators degA hdegA laur hlaur C degC wt hwt d data hdata
  dsimp only
  intro S σ sτ hσ_cont hscalar hQ hbzero hpar hkillτ
  let D : Rτ →ₗ[ℂ] Rτ := opsτ.bulkDerivative (τIndex α)
  let Bfun : {n : ℕ // 0 < n} → Rτ := fun n => D (σ (bR n))
  let G : R → Rτ := fun x => D (σ x)
  let H : R → Rτ := fun x => ∑ n ∈ S, Bfun n * σ (opsR.bulkDerivative n x)
  have hdenR := bulkFreeCoordinatesDense opsR
  have hdenτ := bulkFreeCoordinatesDense opsτ
  have hT2R : T2Space R := hdenR.2.2.1
  have hT2τ : T2Space Rτ := hdenτ.2.2.1
  have hcontR : ContinuousAdd R := hdenR.1
  have hcontτ : ContinuousAdd Rτ := hdenτ.1
  letI : T2Space Rτ := hT2τ
  have hcoordsR : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ R) inferInstance Gens.1 Gens.2.1 Gens.2.2.1 Gens.2.2.2 := by
    refine ⟨?_, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    rfl
  have hkillR_scalar : ∀ (k : {n : ℕ // 0 < n}) (f : laur.1),
      opsR.bulkDerivative k (sR f) = 0 := by
    intro k f
    exact bulkDerivative_canonicalScalar_eq_zero degA hdegA laur C degC wt d data opsR k f
  have hsepτ : ∀ a : Rτ, Continuous (fun x : Rτ => a * x) := by
    obtain ⟨degA', hdegA', laur', hlaur', degC', wt', hwt', data', hdata', s', c', hc', hcoords', hrest'⟩ := opsτ.actual
    have hA : (degreewiseBulkCoordinateCompletion data'.quotData : AlgCat.{0} ℂ) = AlgCat.of ℂ Rτ := hcoords'.1
    cases hA
    have hτ' := eq_of_heq hcoords'.2.1
    rw [hτ']
    exact (degreewiseCompletionSeparatelyContinuousMul data'.quotData).1
  have hD1 : D (1 : Rτ) = 0 := by
    have hm := opsτ.bulkDerivative_mul (τIndex α) (1 : Rτ) 1
    have hp1 : opsτ.parity (1 : Rτ) = 1 := map_one opsτ.parity
    rw [mul_one] at hm
    by_cases hodd : Odd (dτ (τIndex α))
    · simp only [hodd, if_true, hp1, mul_one] at hm
      have h' := congrArg (fun t => t - D 1) hm
      simpa using h'.symm
    · simp only [hodd, if_false, hp1, mul_one] at hm
      have h' := congrArg (fun t => t - D 1) hm
      simpa using h'.symm
  have hR_one : ∀ k : {n : ℕ // 0 < n}, opsR.bulkDerivative k (1 : R) = 0 := by
    intro k
    have hm := opsR.bulkDerivative_mul k (1 : R) 1
    have hp1 : opsR.parity (1 : R) = 1 := map_one opsR.parity
    rw [mul_one] at hm
    by_cases hodd : Odd (d k)
    · simp only [hodd, if_true, hp1, mul_one] at hm
      have h' := congrArg (fun t => t - opsR.bulkDerivative k 1) hm
      simpa using h'.symm
    · simp only [hodd, if_false, hp1, mul_one] at hm
      have h' := congrArg (fun t => t - opsR.bulkDerivative k 1) hm
      simpa using h'.symm
  have hclose_src : ∀ y : R, (∀ k, opsR.bulkDerivative k y = 0) →
      y ∈ closure (Algebra.adjoin ℂ (Set.range sR ∪ Set.range QR) : Set R) := by
    intro y hy
    exact mem_closure_adjoin_of_forall_derivative_eq_zero degA laur degC wt data sR
      hcoordsR HEq.rfl opsR.parity opsR.bulkDerivative
      (fun k => opsR.bulkDerivative_continuous k) opsR.bulkDerivative_mul
      hkillR_scalar (fun k c => opsR.bulkDerivative_Q k c)
      (fun k l => opsR.bulkDerivative_b k l) (fun l => opsR.parity_b l) y hy
  have hJkill : ∀ z ∈ Algebra.adjoin ℂ (Set.range sτ ∪ Set.range Qτ : Set Rτ), D z = 0 := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · rintro _ (⟨f, rfl⟩ | ⟨c, rfl⟩)
      · exact hkillτ f
      · exact opsτ.bulkDerivative_Q (τIndex α) c
    · intro r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
    · intro x y hx hy hx' hy'
      rw [map_add, hx', hy', add_zero]
    · intro x y hx hy hx' hy'
      rw [opsτ.bulkDerivative_mul, hx', hy', zero_mul, mul_zero, add_zero]
  have hkillσ : ∀ y : R, (∀ k, opsR.bulkDerivative k y = 0) → D (σ y) = 0 := by
    intro y hy
    have hcl := hclose_src y hy
    have hsigma_cl : σ y ∈ closure (Algebra.adjoin ℂ (Set.range sτ ∪ Set.range Qτ) : Set Rτ) := by
      have himg := image_closure_subset_closure_image
        (f := σ) (s := (Algebra.adjoin ℂ (Set.range sR ∪ Set.range QR) : Set R)) hσ_cont
      have hy' : σ y ∈ σ '' closure (Algebra.adjoin ℂ (Set.range sR ∪ Set.range QR) : Set R) :=
        ⟨y, hcl, rfl⟩
      refine closure_mono ?_ (himg hy')
      rintro _ ⟨z, hz, rfl⟩
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · rintro _ (⟨f, rfl⟩ | ⟨c, rfl⟩)
        · rw [hscalar f]
          exact Algebra.subset_adjoin (Or.inl (Set.mem_range_self f))
        · rw [hQ c]
          exact Algebra.subset_adjoin (Or.inr (Set.mem_range_self c))
      · intro r
        simp
      · intro x y hx hy hx' hy'
        rw [map_add]
        exact add_mem hx' hy'
      · intro x y hx hy hx' hy'
        rw [map_mul]
        exact mul_mem hx' hy'
    have hclosed : IsClosed {z : Rτ | D z = 0} :=
      isClosed_eq (opsτ.bulkDerivative_continuous (τIndex α)) continuous_zero
    have hsub : (Algebra.adjoin ℂ (Set.range sτ ∪ Set.range Qτ) : Set Rτ) ⊆ {z : Rτ | D z = 0} :=
      hJkill
    exact (closure_minimal hsub hclosed) hsigma_cl
  have hG_mul : ∀ x y : R, G (x * y) =
      G x * σ y + (if Odd (dτ (τIndex α)) then opsτ.parity (σ x) else σ x) * G y := by
    intro x y
    dsimp [G]
    rw [map_mul, opsτ.bulkDerivative_mul]
  have hB_eigen : ∀ n : {n : ℕ // 0 < n},
      opsτ.parity (Bfun n) =
        (-1 : ℂ) ^ (d n + dτ (τIndex α)) • Bfun n := by
    intro n
    let y := σ (bR n)
    have hy_par : opsτ.parity y = (-1 : ℂ) ^ d n • y := by
      dsimp [y]
      rw [← hpar (bR n)]
      have hb : opsR.parity (bR n) = (-1 : ℂ) ^ d n • bR n := opsR.parity_b n
      rw [hb, map_smul]
    have hcomm := (opsτ.commutation).2.2.2.1 (τIndex α) y
    rw [hy_par, map_smul] at hcomm
    have hsq : (-1 : ℂ) ^ (dτ (τIndex α)) * (-1 : ℂ) ^ (dτ (τIndex α)) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h2 := congrArg (fun t => (-1 : ℂ) ^ (dτ (τIndex α)) • t) hcomm
    rw [smul_smul, smul_smul, hsq, one_smul] at h2
    dsimp [Bfun, D]
    rw [← h2]
    congr 1
    rw [← pow_add, Nat.add_comm]
  have hH_mul : ∀ x y : R, H (x * y) =
      H x * σ y + (if Odd (dτ (τIndex α)) then opsτ.parity (σ x) else σ x) * H y := by
    intro x y
    have hBrel : ∀ n ∈ S,
        Bfun n * σ (if Odd (d n) then opsR.parity x else x) =
          (if Odd (dτ (τIndex α)) then opsτ.parity (σ x) else σ x) * Bfun n := by
      intro n hn
      have hmul := (parity_supercommute opsτ).2 (σ x) (Bfun n) (d n) (dτ (τIndex α)) (hB_eigen n)
      have hσ_if : σ (if Odd (d n) then opsR.parity x else x) =
          if Odd (d n) then opsτ.parity (σ x) else σ x := by
        by_cases hodd : Odd (d n)
        · rw [if_pos hodd, if_pos hodd]
          exact hpar x
        · rw [if_neg hodd, if_neg hodd]
      rw [hσ_if]
      exact hmul
    dsimp [H, Bfun, D]
    calc ∑ n ∈ S, opsτ.bulkDerivative (τIndex α) (σ (bR n)) *
          σ (opsR.bulkDerivative n (x * y))
        = ∑ n ∈ S,
            ((opsτ.bulkDerivative (τIndex α) (σ (bR n)) *
                σ (opsR.bulkDerivative n x)) * σ y +
              (opsτ.bulkDerivative (τIndex α) (σ (bR n)) *
                σ (if Odd (d n) then opsR.parity x else x)) *
                σ (opsR.bulkDerivative n y)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have h2 : σ (opsR.bulkDerivative n (x * y)) =
              σ (opsR.bulkDerivative n x) * σ y +
                σ (if Odd (d n) then opsR.parity x else x) * σ (opsR.bulkDerivative n y) := by
            rw [opsR.bulkDerivative_mul, map_add, map_mul, map_mul]
          simp only [h2, mul_add, mul_assoc]
    _ = (∑ n ∈ S, opsτ.bulkDerivative (τIndex α) (σ (bR n)) *
            σ (opsR.bulkDerivative n x)) * σ y +
          (if Odd (dτ (τIndex α)) then opsτ.parity (σ x) else σ x) *
            (∑ n ∈ S, opsτ.bulkDerivative (τIndex α) (σ (bR n)) *
              σ (opsR.bulkDerivative n y)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro n hn
          rw [hBrel n hn, mul_assoc]
  have hEq_adjoin : ∀ x ∈ Algebra.adjoin ℂ
      ({y : R | (∀ k, opsR.bulkDerivative k y = 0) ∧ opsR.parity y = y} ∪ Set.range bR : Set R),
      G x = H x := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨hyker, hypar⟩ | ⟨n, rfl⟩
      · have hGy : G y = 0 := by
          dsimp [G]
          exact hkillσ y hyker
        have hHy : H y = 0 := by
          dsimp [H]
          apply Finset.sum_eq_zero
          intro n hn
          rw [hyker n, map_zero, mul_zero]
        rw [hGy, hHy]
      · dsimp [G, H]
        by_cases hn : n ∈ S
        · have hsum : (∑ l ∈ S,
              opsτ.bulkDerivative (τIndex α) (σ (bR l)) *
                σ (opsR.bulkDerivative l (bR n))) =
              opsτ.bulkDerivative (τIndex α) (σ (bR n)) := by
            refine (Finset.sum_eq_single n ?_ ?_).trans ?_
            · intro l hl hln
              rw [opsR.bulkDerivative_b l n, if_neg hln, map_zero, mul_zero]
            · intro hnot; exact absurd hn hnot
            · rw [opsR.bulkDerivative_b n n, if_pos rfl, map_one, mul_one]
          rw [hsum]
        · rw [hbzero n hn, map_zero]
          symm
          apply Finset.sum_eq_zero
          intro l hl
          have hln : l ≠ n := fun h => hn (h ▸ hl)
          rw [opsR.bulkDerivative_b l n, if_neg hln, map_zero, mul_zero]
    · intro r
      have hGalg : G (algebraMap ℂ R r) = 0 := by
        dsimp [G]
        rw [σ.commutes r, Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
      have hHalg : H (algebraMap ℂ R r) = 0 := by
        dsimp [H]
        apply Finset.sum_eq_zero
        intro n hn
        have hsrc : opsR.bulkDerivative n (algebraMap ℂ R r) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hR_one n, smul_zero]
        rw [hsrc, map_zero, mul_zero]
      rw [hGalg, hHalg]
    · intro x y hx hy hx' hy'
      have hx'' : D (σ x) = H x := by simpa [G] using hx'
      have hy'' : D (σ y) = H y := by simpa [G] using hy'
      calc G (x + y) = D (σ x + σ y) := by dsimp [G]; rw [map_add]
        _ = D (σ x) + D (σ y) := map_add D _ _
        _ = H x + H y := by rw [hx'', hy'']
        _ = H (x + y) := by
              dsimp [H]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro n hn
              rw [map_add, map_add, mul_add]
    · intro x y hx hy hx' hy'
      calc G (x * y) = G x * σ y + (if Odd (dτ (τIndex α)) then opsτ.parity (σ x) else σ x) * G y := hG_mul x y
        _ = H x * σ y + (if Odd (dτ (τIndex α)) then opsτ.parity (σ x) else σ x) * H y := by rw [hx', hy']
        _ = H (x * y) := (hH_mul x y).symm
  have hG_cont : Continuous G := by
    dsimp [G, D]
    exact (opsτ.bulkDerivative_continuous (τIndex α)).comp hσ_cont
  have hH_cont : Continuous H := by
    dsimp [H, Bfun, D]
    apply continuous_finsetSum
    intro n hn
    exact (hsepτ (opsτ.bulkDerivative (τIndex α) (σ (bR n)))).comp
      (hσ_cont.comp (opsR.bulkDerivative_continuous n))
  have hGH : G = H :=
    Continuous.ext_on hdenR.2.2.2 hG_cont hH_cont (fun y hy => hEq_adjoin y hy)
  intro x
  exact congrFun hGH x

/-- Finite-sum divisor chain rule for the substitution `σ : R → Rτ`: the curve derivation in a
divisor direction of `σ x` is the image of the source curve derivation plus the finite sum of the
corrections over the master support. -/
theorem sigma_curve_chain_rule
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) degA hdegA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {n : ℕ // 0 < n} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      C inferInstance degC wt d)
    (hdata : data = @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
      C inferInstance degC wt hwt d)
    (K : Type) [Fintype K] (α : K)
    (τIndex : K ↪ {n : ℕ // 0 < n}) (dτ : {n : ℕ // 0 < n} → ℕ)
    {Rτ : Type} [Ring Rτ] [Algebra ℂ Rτ] [TopologicalSpace Rτ]
    (zτ aτ : Rτ) (Qτ : C → Rτ) (bτ : {n : ℕ // 0 < n} → Rτ)
    (opsτ : LaurentConeBulkOperators Rτ C dτ zτ aτ Qτ bτ) :
    let R : AlgCat.{0} ℂ := degreewiseBulkCoordinateCompletion data.quotData
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    let opsR :=
      canonicalLaurentConeBulkOperators degA hdegA laur hlaur C degC wt hwt d data hdata
    ∀ (S : Finset {n : ℕ // 0 < n})
      (σ : (degreewiseBulkCoordinateCompletion data.quotData : Type) →ₐ[ℂ] Rτ)
      (sτ : laur.1 → Rτ),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData) _ σ →
      (∀ f : laur.1,
        σ (laurentConeBulkScalar degA laur C degC wt d data f) = sτ f) →
      (∀ c : C,
        σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) = Qτ c) →
      (∀ n ∉ S,
        σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 n) = 0) →
      (∀ x : (degreewiseBulkCoordinateCompletion data.quotData : Type),
        σ (opsR.parity x) = opsτ.parity (σ x)) →
      (∀ (χ : C →+ ℂ) (w : ℂ) (f : laur.1),
        σ (opsR.curveDerivation χ w
          (laurentConeBulkScalar degA laur C degC wt d data f)) =
          opsτ.curveDerivation χ w (sτ f)) →
      ∀ (χ : C →+ ℂ) (w : ℂ),
        ∀ x : (degreewiseBulkCoordinateCompletion data.quotData : Type),
          opsτ.curveDerivation χ w (σ x) =
            σ (opsR.curveDerivation χ w x) +
              ∑ n ∈ S,
                opsτ.curveDerivation χ w
                  (σ ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 n)) *
                σ (opsR.bulkDerivative n x) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let R : Type := (degreewiseBulkCoordinateCompletion data.quotData : Type)
  letI : TopologicalSpace R := degreewiseCompletionTopology data.quotData
  let Gens := laurentConeBulkGenerators degA laur C degC wt d data
  let bR : {n : ℕ // 0 < n} → R := Gens.2.2.2
  let QR : C → R := Gens.2.2.1
  let sR : laur.1 → R := laurentConeBulkScalar degA laur C degC wt d data
  let opsR :=
    canonicalLaurentConeBulkOperators degA hdegA laur hlaur C degC wt hwt d data hdata
  dsimp only
  intro S σ sτ hσ_cont hscalar hQ hbzero hpar hscalar_curve
  intro χ w
  let E : Rτ →ₗ[ℂ] Rτ := opsτ.curveDerivation χ w
  let Bfun : {n : ℕ // 0 < n} → Rτ := fun n => E (σ (bR n))
  let G : R → Rτ := fun x => E (σ x)
  let H : R → Rτ := fun x => σ (opsR.curveDerivation χ w x) +
    ∑ n ∈ S, Bfun n * σ (opsR.bulkDerivative n x)
  have hdenR := bulkFreeCoordinatesDense opsR
  have hdenτ := bulkFreeCoordinatesDense opsτ
  letI : T2Space Rτ := hdenτ.2.2.1
  letI : ContinuousAdd Rτ := hdenτ.1
  letI : ContinuousConstSMul ℂ Rτ := hdenτ.2.1
  have hcoordsR : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ R) inferInstance Gens.1 Gens.2.1 Gens.2.2.1 Gens.2.2.2 := by
    refine ⟨?_, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    rfl
  have hkillR_scalar : ∀ (k : {n : ℕ // 0 < n}) (f : laur.1),
      opsR.bulkDerivative k (sR f) = 0 := by
    intro k f
    exact bulkDerivative_canonicalScalar_eq_zero degA hdegA laur C degC wt d data opsR k f
  have hsepτ : ∀ a : Rτ, Continuous (fun x : Rτ => a * x) := by
    obtain ⟨degA', hdegA', laur', hlaur', degC', wt', hwt', data', hdata', s', c', hc', hcoords', hrest'⟩ := opsτ.actual
    have hA : (degreewiseBulkCoordinateCompletion data'.quotData : AlgCat.{0} ℂ) = AlgCat.of ℂ Rτ := hcoords'.1
    cases hA
    have hτ' := eq_of_heq hcoords'.2.1
    rw [hτ']
    exact (degreewiseCompletionSeparatelyContinuousMul data'.quotData).1
  have hE1 : E (1 : Rτ) = 0 := by
    have hm := opsτ.curveDerivation_mul χ w (1 : Rτ) 1
    rw [mul_one] at hm
    have h' := congrArg (fun t => t - E 1) hm
    simpa using h'.symm
  have hR1 : opsR.curveDerivation χ w (1 : R) = 0 := by
    have hm := opsR.curveDerivation_mul χ w (1 : R) 1
    rw [mul_one] at hm
    have h' := congrArg (fun t => t - opsR.curveDerivation χ w 1) hm
    simpa using h'.symm
  have hclose_src : ∀ y : R, (∀ k, opsR.bulkDerivative k y = 0) →
      y ∈ closure (Algebra.adjoin ℂ (Set.range sR ∪ Set.range QR) : Set R) := by
    intro y hy
    exact mem_closure_adjoin_of_forall_derivative_eq_zero degA laur degC wt data sR
      hcoordsR HEq.rfl opsR.parity opsR.bulkDerivative
      (fun k => opsR.bulkDerivative_continuous k) opsR.bulkDerivative_mul
      hkillR_scalar (fun k c => opsR.bulkDerivative_Q k c)
      (fun k l => opsR.bulkDerivative_b k l) (fun l => opsR.parity_b l) y hy
  have hdiff_closure : ∀ y : R, (∀ k, opsR.bulkDerivative k y = 0) →
      E (σ y) = σ (opsR.curveDerivation χ w y) := by
    intro y hy
    let L : R → Rτ := fun z => E (σ z) - σ (opsR.curveDerivation χ w z)
    have hL0 : ∀ z ∈ Algebra.adjoin ℂ (Set.range sR ∪ Set.range QR : Set R), L z = 0 := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · rintro _ (⟨f, rfl⟩ | ⟨c, rfl⟩)
        · dsimp only [L, E]
          rw [hscalar f, hscalar_curve χ w f, sub_self]
        · dsimp only [L, E]
          rw [hQ c, opsR.curveDerivation_Q, map_smul,
            opsτ.curveDerivation_Q, hQ c, sub_self]
      · intro r
        have h1 : E (algebraMap ℂ Rτ r) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hE1, smul_zero]
        have h2 : opsR.curveDerivation χ w (algebraMap ℂ R r) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hR1, smul_zero]
        dsimp only [L, E]
        rw [σ.commutes r, h1, h2, map_zero, sub_zero]
      · intro x z hx hz hx' hz'
        have hx'' : E (σ x) = σ (opsR.curveDerivation χ w x) := by
          have h := hx'
          dsimp [L] at h
          exact sub_eq_zero.mp h
        have hz'' : E (σ z) = σ (opsR.curveDerivation χ w z) := by
          have h := hz'
          dsimp [L] at h
          exact sub_eq_zero.mp h
        calc E (σ (x + z)) - σ (opsR.curveDerivation χ w (x + z))
            = (E (σ x) + E (σ z)) -
                (σ (opsR.curveDerivation χ w x) + σ (opsR.curveDerivation χ w z)) := by
                simp only [map_add]
          _ = 0 := by rw [hx'', hz'', sub_self]
      · intro x z hx hz hx' hz'
        have hx'' : E (σ x) = σ (opsR.curveDerivation χ w x) := by
          have h := hx'
          dsimp [L] at h
          exact sub_eq_zero.mp h
        have hz'' : E (σ z) = σ (opsR.curveDerivation χ w z) := by
          have h := hz'
          dsimp [L] at h
          exact sub_eq_zero.mp h
        dsimp only [L, E]
        rw [map_mul σ x z, opsτ.curveDerivation_mul χ w (σ x) (σ z),
          opsR.curveDerivation_mul χ w x z, map_add,
          map_mul σ (opsR.curveDerivation χ w x) z,
          map_mul σ x (opsR.curveDerivation χ w z), hx'', hz'', sub_self]
    have hLa : Continuous (fun x : R => E (σ x)) :=
      (opsτ.curveDerivation_continuous χ w).comp hσ_cont
    have hLb : Continuous (fun x : R => σ (opsR.curveDerivation χ w x)) :=
      hσ_cont.comp (opsR.curveDerivation_continuous χ w)
    have hL_cont : Continuous L := by
      refine (hLa.add (hLb.const_smul (-1 : ℂ))).congr fun x => ?_
      change E (σ x) + (-1 : ℂ) • σ (opsR.curveDerivation χ w x) =
        E (σ x) - σ (opsR.curveDerivation χ w x)
      rw [neg_one_smul, sub_eq_add_neg]
    have hclosed : IsClosed {z : R | L z = 0} :=
      isClosed_eq hL_cont continuous_zero
    have hsub : (Algebra.adjoin ℂ (Set.range sR ∪ Set.range QR) : Set R) ⊆
        {z : R | L z = 0} := hL0
    have hLy : L y = 0 := (closure_minimal hsub hclosed) (hclose_src y hy)
    exact sub_eq_zero.mp hLy
  have hG_mul : ∀ x y : R, G (x * y) = G x * σ y + σ x * G y := by
    intro x y
    dsimp [G]
    rw [map_mul, opsτ.curveDerivation_mul]
  have hB_eigen : ∀ n : {n : ℕ // 0 < n},
      opsτ.parity (Bfun n) = (-1 : ℂ) ^ (d n + 0) • Bfun n := by
    intro n
    let y := σ (bR n)
    have hy_par : opsτ.parity y = (-1 : ℂ) ^ d n • y := by
      dsimp [y]
      rw [← hpar (bR n)]
      have hb : opsR.parity (bR n) = (-1 : ℂ) ^ d n • bR n := opsR.parity_b n
      rw [hb, map_smul]
    have hcomm := (opsτ.commutation).2.2.2.2 χ w y
    rw [hy_par, map_smul] at hcomm
    dsimp [Bfun, E]
    rw [← hcomm]
  have hBrel : ∀ (x : R), ∀ n ∈ S,
      Bfun n * σ (if Odd (d n) then opsR.parity x else x) = σ x * Bfun n := by
    intro x n hn
    have hmul := (parity_supercommute opsτ).2 (σ x) (Bfun n) (d n) 0 (hB_eigen n)
    have hσ_if : σ (if Odd (d n) then opsR.parity x else x) =
        if Odd (d n) then opsτ.parity (σ x) else σ x := by
      by_cases hodd : Odd (d n)
      · rw [if_pos hodd, if_pos hodd]
        exact hpar x
      · rw [if_neg hodd, if_neg hodd]
    have hzero : ¬ Odd 0 := by decide
    simp only [hzero, if_false] at hmul
    rw [hσ_if]
    exact hmul
  have hH_mul : ∀ x y : R, H (x * y) = H x * σ y + σ x * H y := by
    intro x y
    have hDxy : σ (opsR.curveDerivation χ w (x * y)) =
        σ (opsR.curveDerivation χ w x) * σ y +
          σ x * σ (opsR.curveDerivation χ w y) := by
      rw [opsR.curveDerivation_mul, map_add, map_mul, map_mul]
    have hsum_e :
        (∑ n ∈ S, E (σ (bR n)) * σ (opsR.bulkDerivative n (x * y))) =
          (∑ n ∈ S, E (σ (bR n)) * σ (opsR.bulkDerivative n x)) * σ y +
            σ x * (∑ n ∈ S, E (σ (bR n)) * σ (opsR.bulkDerivative n y)) := by
      calc ∑ n ∈ S, E (σ (bR n)) * σ (opsR.bulkDerivative n (x * y))
          = ∑ n ∈ S,
              ((E (σ (bR n)) * σ (opsR.bulkDerivative n x)) * σ y +
                (E (σ (bR n)) *
                  σ (if Odd (d n) then opsR.parity x else x)) *
                  σ (opsR.bulkDerivative n y)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have h2 : σ (opsR.bulkDerivative n (x * y)) =
                σ (opsR.bulkDerivative n x) * σ y +
                  σ (if Odd (d n) then opsR.parity x else x) * σ (opsR.bulkDerivative n y) := by
              rw [opsR.bulkDerivative_mul, map_add, map_mul, map_mul]
            simp only [h2, mul_add, mul_assoc]
          _ = (∑ n ∈ S, E (σ (bR n)) * σ (opsR.bulkDerivative n x)) * σ y +
                σ x * (∑ n ∈ S, E (σ (bR n)) * σ (opsR.bulkDerivative n y)) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro n hn
            rw [hBrel x n hn, mul_assoc]
    dsimp [H, Bfun, E]
    calc σ (opsR.curveDerivation χ w (x * y)) +
          ∑ n ∈ S, opsτ.curveDerivation χ w (σ (bR n)) *
            σ (opsR.bulkDerivative n (x * y))
        = (σ (opsR.curveDerivation χ w x) * σ y +
              σ x * σ (opsR.curveDerivation χ w y)) +
            ((∑ n ∈ S, opsτ.curveDerivation χ w (σ (bR n)) *
                σ (opsR.bulkDerivative n x)) * σ y +
              σ x * (∑ n ∈ S, opsτ.curveDerivation χ w (σ (bR n)) *
                σ (opsR.bulkDerivative n y))) := by
          rw [hDxy, hsum_e]
      _ = (σ (opsR.curveDerivation χ w x) +
              ∑ n ∈ S, opsτ.curveDerivation χ w (σ (bR n)) *
                σ (opsR.bulkDerivative n x)) * σ y +
            σ x * (σ (opsR.curveDerivation χ w y) +
              ∑ n ∈ S, opsτ.curveDerivation χ w (σ (bR n)) *
                σ (opsR.bulkDerivative n y)) := by
          rw [add_mul, mul_add]
          abel
  have hEq_adjoin : ∀ x ∈ Algebra.adjoin ℂ
      ({y : R | (∀ k, opsR.bulkDerivative k y = 0) ∧ opsR.parity y = y} ∪ Set.range bR : Set R),
      G x = H x := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨hyker, hypar⟩ | ⟨n, rfl⟩
      · have hGy : G y = σ (opsR.curveDerivation χ w y) := by
          dsimp [G, E]
          exact hdiff_closure y hyker
        have hHy : H y = σ (opsR.curveDerivation χ w y) := by
          dsimp [H]
          have hsum0 : (∑ l ∈ S, Bfun l * σ (opsR.bulkDerivative l y)) = 0 := by
            apply Finset.sum_eq_zero
            intro l hl
            rw [hyker l, map_zero, mul_zero]
          rw [hsum0, add_zero]
        rw [hGy, hHy]
      · dsimp [G, H]
        have hDb : opsR.curveDerivation χ w (bR n) = 0 := opsR.curveDerivation_b χ w n
        rw [hDb, map_zero, zero_add]
        by_cases hn : n ∈ S
        · symm
          refine (Finset.sum_eq_single n ?_ ?_).trans ?_
          · intro l hl hln
            rw [opsR.bulkDerivative_b l n, if_neg hln, map_zero, mul_zero]
          · intro hnot; exact absurd hn hnot
          · rw [opsR.bulkDerivative_b n n, if_pos rfl, map_one, mul_one]
        · rw [hbzero n hn, map_zero]
          symm
          apply Finset.sum_eq_zero
          intro l hl
          have hln : l ≠ n := fun h => hn (h ▸ hl)
          rw [opsR.bulkDerivative_b l n, if_neg hln, map_zero, mul_zero]
    · intro r
      have hGalg : G (algebraMap ℂ R r) = 0 := by
        dsimp [G, E]
        rw [σ.commutes r, Algebra.algebraMap_eq_smul_one, map_smul, hE1, smul_zero]
      have hHalg : H (algebraMap ℂ R r) = 0 := by
        dsimp [H]
        have hsrc : opsR.curveDerivation χ w (algebraMap ℂ R r) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hR1, smul_zero]
        have hsum0 : (∑ l ∈ S, Bfun l * σ (opsR.bulkDerivative l (algebraMap ℂ R r))) = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          have hs : opsR.bulkDerivative l (algebraMap ℂ R r) = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, map_smul]
            have h1 : opsR.bulkDerivative l (1 : R) = 0 := by
              have hm := opsR.bulkDerivative_mul l (1 : R) 1
              have hp1 : opsR.parity (1 : R) = 1 := map_one opsR.parity
              rw [mul_one] at hm
              by_cases hodd : Odd (d l)
              · simp only [hodd, if_true, hp1, mul_one] at hm
                have h' := congrArg (fun t => t - opsR.bulkDerivative l 1) hm
                simpa using h'.symm
              · simp only [hodd, if_false, hp1, mul_one] at hm
                have h' := congrArg (fun t => t - opsR.bulkDerivative l 1) hm
                simpa using h'.symm
            rw [h1, smul_zero]
          rw [hs, map_zero, mul_zero]
        rw [hsrc, map_zero, zero_add, hsum0]
      rw [hGalg, hHalg]
    · intro x y hx hy hx' hy'
      have hx'' : E (σ x) = H x := by simpa [G] using hx'
      have hy'' : E (σ y) = H y := by simpa [G] using hy'
      calc G (x + y) = E (σ x + σ y) := by dsimp [G]; rw [map_add]
        _ = E (σ x) + E (σ y) := map_add E _ _
        _ = H x + H y := by rw [hx'', hy'']
        _ = H (x + y) := by
              have hsum : (∑ n ∈ S, Bfun n * σ (opsR.bulkDerivative n (x + y))) =
                  (∑ n ∈ S, Bfun n * σ (opsR.bulkDerivative n x)) +
                    (∑ n ∈ S, Bfun n * σ (opsR.bulkDerivative n y)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro n hn
                rw [map_add, map_add, mul_add]
              have hD : σ (opsR.curveDerivation χ w (x + y)) =
                  σ (opsR.curveDerivation χ w x) + σ (opsR.curveDerivation χ w y) := by
                rw [map_add, map_add]
              dsimp only [H]
              rw [hD, hsum]
              abel
    · intro x y hx hy hx' hy'
      calc G (x * y) = G x * σ y + σ x * G y := hG_mul x y
        _ = H x * σ y + σ x * H y := by rw [hx', hy']
        _ = H (x * y) := (hH_mul x y).symm
  have hG_cont : Continuous G := by
    dsimp [G, E]
    exact (opsτ.curveDerivation_continuous χ w).comp hσ_cont
  have hH_cont : Continuous H := by
    dsimp [H, Bfun, E]
    refine (hσ_cont.comp (opsR.curveDerivation_continuous χ w)).add ?_
    apply continuous_finsetSum
    intro n hn
    exact (hsepτ (opsτ.curveDerivation χ w (σ (bR n)))).comp
      (hσ_cont.comp (opsR.bulkDerivative_continuous n))
  have hGH : G = H :=
    Continuous.ext_on hdenR.2.2.2 hG_cont hH_cont (fun y hy => hEq_adjoin y hy)
  intro x
  exact congrFun hGH x


end HodgeAtoms

end

