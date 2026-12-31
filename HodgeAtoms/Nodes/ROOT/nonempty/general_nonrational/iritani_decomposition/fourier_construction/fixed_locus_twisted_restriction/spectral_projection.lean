module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {X A : C}


/-- When the error is killed by the first operator on the left, the
projection of the second generalized zero summand factors through the
first projection. -/
theorem bigJFixed_spectral_projection {a b : A ⟶ A} (h : a ≫ (b - a) = 0)
    (n : ℕ) {Y : C} (P : Retract X A) (T : Retract Y A)
    (hp : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] a) P)
    (ht : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) T) :
    P.r ≫ P.i ≫ T.r = T.r := by
  have eq : (fun v : A ⟶ A => v ≫ v)^[n] a ≫ (fun v : A ⟶ A => v ≫ v)^[n] b =
      (fun v : A ⟶ A => v ≫ v)^[n] a ≫ (fun v : A ⟶ A => v ≫ v)^[n] a := by
    clear hp ht
    induction n with
    | zero => exact sub_eq_zero.mp (by rw [← Preadditive.comp_sub]; exact h)
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      generalize (fun v : A ⟶ A => v ≫ v)^[n] a = r at ih ⊢
      generalize (fun v : A ⟶ A => v ≫ v)^[n] b = s at ih ⊢
      rw [Category.assoc,← Category.assoc r s,ih,Category.assoc r r s,ih,Category.assoc]
  obtain ⟨_,tr,_⟩ := (bigJFixed_spectral_retract_iff ..).mp ht
  obtain ⟨_,pr,pu⟩ := (bigJFixed_spectral_retract_iff ..).mp (bigJFixed_spectral_iterate hp 1)
  rw [Function.iterate_one] at pr pu
  apply (cancel_epi (((fun v : A ⟶ A => v ≫ v)^[n] a ≫ (fun v : A ⟶ A => v ≫ v)^[n] a)
    + P.r ≫ P.i)).mp
  rw [Preadditive.add_comp,Preadditive.add_comp,← Category.assoc,pr,zero_comp,
    ← eq,Category.assoc ((fun v : A ⟶ A => v ≫ v)^[n] a),tr,comp_zero,zero_add,zero_add]
  simp

end HodgeAtoms.Stack
