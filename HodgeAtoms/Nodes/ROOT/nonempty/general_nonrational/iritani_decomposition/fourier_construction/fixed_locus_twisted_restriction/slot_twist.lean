module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_step

public section
namespace HodgeAtoms

/-- Move one entry to the front of an ordered word, applying the specified
endomorphism to exactly those entries preceding it. -/
theorem bigJFixed_slot_twist {H : Type} [Ring H] (t : H →+* H)
    {s : ℕ} (j : Fin s) (w : Fin s → H) (h : ∀ b, b * w j = w j * t b) :
    (List.ofFn w).prod = w j * (List.ofFn fun i =>
      if i = j then 1 else if i < j then t (w i) else w i).prod := by
  induction s with
  | zero => exact Fin.elim0 j
  | succ s ih =>
    cases j using Fin.cases with
    | zero =>
      rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
      simp
    | succ j =>
      rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
      rw [ih j (fun i => w i.succ) h,← mul_assoc,h,mul_assoc]
      simp [Ne.symm (Fin.succ_ne_zero j)]
end HodgeAtoms
