module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula

/-!
The ideals of the completed cone-bulk ring given by the sum of the curve energy and the bulk order.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The elements whose coefficients vanish below the total order `p` (curve energy plus the order of
the bulk monomial) form an ideal of the completed cone-bulk ring. -/
theorem exists_coneBulk_orderIdeals
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (hfin : ∀ b : ℕ, {β | energy β < b}.Finite) :
    let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
    let coeff := coneBulkCoefficient data
    ∃ I : ℕ → Ideal 𝓡, ∀ p x, x ∈ I p ↔
      ∀ β ν, energy β + (ν.1.sum (fun n m => n.val.val * m) + ∑ n ∈ ν.2, n.val.val) < p →
        coeff β ν x = 0 := by
  classical
  intro 𝓡 coeff
  obtain ⟨hM⟩ := nonempty_hasAntidiagonal_of_energy energy hfin
  letI := hM
  refine ⟨fun p =>
    { carrier := {x : degreewiseBulkCoordinateCompletion data.quotData |
        ∀ β ν, energy β + (ν.1.sum (fun n m => n.val.val * m) + ∑ n ∈ ν.2, n.val.val) < p →
          coneBulkCoefficient data β ν x = 0}
      zero_mem' := by
        intro β ν hβν
        exact (coneBulkCoefficient data β ν).map_zero
      add_mem' := by
        intro x y hx hy β ν hβν
        rw [map_add, hx β ν hβν, hy β ν hβν, add_zero]
      smul_mem' := by
        intro r x hx β ν hβν
        rw [smul_eq_mul, coneBulkCoefficient_mul]
        refine Finset.sum_eq_zero fun e he =>
          Finset.sum_eq_zero fun q hq =>
            Finset.sum_eq_zero fun s _hs => ?_
        have heβ : e.1 + e.2 = β := Finset.mem_antidiagonal.mp he
        have hqν : q.1 + q.2 = ν.1 := Finset.mem_antidiagonal.mp hq
        have hene : energy e.2 ≤ energy β := by
          have h := map_add energy e.1 e.2
          rw [heβ] at h
          omega
        have hsum : ν.1.sum (fun n m => n.val.val * m) =
            q.1.sum (fun n m => n.val.val * m) + q.2.sum (fun n m => n.val.val * m) := by
          rw [← hqν]
          exact Finsupp.sum_add_index' (fun a => Nat.mul_zero _) (fun a b₁ b₂ => Nat.mul_add _ _ _)
        have hq2 : q.2.sum (fun n m => n.val.val * m) ≤
            ν.1.sum (fun n m => n.val.val * m) := by
          rw [hsum]
          exact Nat.le_add_left _ _
        have hsodd : ∑ n ∈ ν.2 \ s, n.val.val ≤ ∑ n ∈ ν.2, n.val.val :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun n _ _ => Nat.zero_le _)
        have hord : energy e.2 +
            (q.2.sum (fun n m => n.val.val * m) + ∑ n ∈ ν.2 \ s, n.val.val) < p := by
          omega
        rw [hx e.2 (q.2, ν.2 \ s) hord, mul_zero, smul_zero] },
    fun p x => Iff.rfl⟩

end HodgeAtoms
