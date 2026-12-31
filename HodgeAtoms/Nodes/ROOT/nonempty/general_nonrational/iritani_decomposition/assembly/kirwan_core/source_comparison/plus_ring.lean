module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import Mathlib.Algebra.FiniteSupport.Basic

/-!
The subring of order at least zero of the scalar ring of the blowup, and its order ideals.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The elements of order at least `0` in the scalar ring of the blowup form a subring that contains
the constants; in it the elements of order at least `p` form an ideal. -/
theorem exists_blowupLaurent_plusRing (r : ℤ) :
    let laur := blowupLaurent ℂ r
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∃ (Rplus : Subring laur.carrier) (scalarplus : ℂ →+* Rplus) (Jplus : ℕ → Ideal Rplus),
      (∀ x, x ∈ Rplus ↔ x ∈ laurentOrderFiltration laur 0) ∧
      Rplus.subtype.comp scalarplus = algebraMap ℂ laur.carrier ∧
      ∀ p x, x ∈ Jplus p ↔
        ∀ z k, k < (p : ℤ) → laur.presentation.coefficient z k x.val = 0 := by
  classical
  let laur := blowupLaurent ℂ r
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  have hdegA : (if Even r then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> omega
  -- The general product law on the order filtration.
  have h_mul : ∀ {du : ℤ} (L : LaurentGradedCompletionData ℂ 2 du)
      {m n : ℤ} {x y : L.carrier},
      x ∈ laurentOrderFiltration L m →
      y ∈ laurentOrderFiltration L n →
      (letI : CommRing L.carrier := L.commRing
       letI : Algebra ℂ L.carrier := L.algebra
       x * y) ∈ laurentOrderFiltration L (m + n) := by
    intro du L m n x y hx hy
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    change x * y ∈ laurentOrderFiltration L (m + n)
    rw [mem_laurentOrderFiltration_iff] at hx hy ⊢
    intro j k hk
    have hmul := (laurentCoefficient_mul du L x y j k).2
    rw [hmul]
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    apply Finset.sum_eq_zero
    intro q _
    by_cases ha : a < m
    · rw [hx q.1 a ha, zero_mul]
    · have hka : k - a < n := by omega
      rw [hy q.2 (k - a) hka, mul_zero]
  have h_one_mem : (1 : laur.carrier) ∈ laurentOrderFiltration laur 0 := by
    rw [mem_laurentOrderFiltration_iff]
    intro j k hk
    rw [laurentCoefficient_one laur.presentation j k]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  have h_const_mem_raw : ∀ c : ℂ,
      algebraMap ℂ laur.carrier c ∈ laurentOrderFiltration laur 0 := by
    intro c
    rw [mem_laurentOrderFiltration_iff]
    intro j k hk
    have hy : algebraMap ℂ laur.carrier c ∈ laur.grading 0 :=
      laur.presentation.algebraMap_mem c
    have hne : (0 : ℤ) ≠ (j : ℤ) * 2 +
        k * (if Even r then (-2 : ℤ) else -1) := by
      have hkneg : k < 0 := by omega
      have hpos : 0 < k * (if Even r then (-2 : ℤ) else -1) :=
        mul_pos_of_neg_of_neg hkneg hdegA
      have hj2 : 0 ≤ (j : ℤ) * 2 := by positivity
      have hsum : 0 < (j : ℤ) * 2 +
          k * (if Even r then (-2 : ℤ) else -1) := by linarith
      omega
    have h := laur.presentation.coefficient_eq_zero j k 0
      ((laur.presentation.degreeEquiv 0).symm
        ⟨algebraMap ℂ laur.carrier c, hy⟩) hne
    rwa [LinearEquiv.apply_symm_apply] at h
  let Rplus : Subring laur.carrier :=
    { carrier := {x : laur.carrier | x ∈ laurentOrderFiltration laur 0}
      zero_mem' := (laurentOrderFiltration laur 0).zero_mem
      add_mem' := by
        intro a b ha hb
        exact (laurentOrderFiltration laur 0).add_mem ha hb
      neg_mem' := by
        intro a ha
        exact (laurentOrderFiltration laur 0).neg_mem ha
      one_mem' := h_one_mem
      mul_mem' := by
        intro a b ha hb
        have hm := h_mul (du := if Even r then (-2 : ℤ) else -1) laur
          (m := 0) (n := 0) ha hb
        simpa using hm }
  have h_const_mem : ∀ c : ℂ, algebraMap ℂ laur.carrier c ∈ Rplus :=
    fun c => h_const_mem_raw c
  let scalarplus : ℂ →+* Rplus :=
    (algebraMap ℂ laur.carrier).codRestrict Rplus h_const_mem
  let Jplus : ℕ → Ideal Rplus := fun p =>
    { carrier := {x : Rplus | x.val ∈ laurentOrderFiltration laur (p : ℤ)}
      zero_mem' := by
        change (0 : laur.carrier) ∈ laurentOrderFiltration laur (p : ℤ)
        exact (laurentOrderFiltration laur (p : ℤ)).zero_mem
      add_mem' := by
        intro a b ha hb
        change a.val + b.val ∈ laurentOrderFiltration laur (p : ℤ)
        exact (laurentOrderFiltration laur (p : ℤ)).add_mem ha hb
      smul_mem' := by
        intro c x hx
        rw [smul_eq_mul]
        have hc : c.val ∈ laurentOrderFiltration laur 0 := c.property
        have hm := h_mul (du := if Even r then (-2 : ℤ) else -1) laur
          (m := 0) (n := (p : ℤ)) hc hx
        have hm' : c.val * x.val ∈
            laurentOrderFiltration laur ((0 : ℤ) + (p : ℤ)) := hm
        simpa using hm' }
  refine ⟨Rplus, scalarplus, Jplus, ?_, ?_, ?_⟩
  · intro x
    rfl
  · ext c
    rfl
  · intro p x
    change x.val ∈ laurentOrderFiltration laur (p : ℤ) ↔
      ∀ z k, k < (p : ℤ) → laur.presentation.coefficient z k x.val = 0
    rw [mem_laurentOrderFiltration_iff]

end HodgeAtoms
