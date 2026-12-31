module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] {X A : C}


/-- A correction on which the old operator acts invertibly on the left
vanishes after restriction to a generalized zero summand. -/
theorem bigJFixed_spectral_vanish {a c e : A ⟶ A} (h : a ≫ e = e ≫ c)
    [IsIso c] (n : ℕ) (i : X ⟶ A)
    (hi : i ≫ (fun v : A ⟶ A => v ≫ v)^[n] a = 0) :
    i ≫ e = 0 := by
  suffices ∃ t : A ⟶ A, IsIso t ∧ (fun v : A ⟶ A => v ≫ v)^[n] a ≫ e = e ≫ t by
    obtain ⟨t,ht,he⟩ := this
    apply (cancel_mono t).mp
    rw [Category.assoc,← he,← Category.assoc,hi,zero_comp,zero_comp]
  clear hi
  induction n with
  | zero => exact ⟨c,inferInstance,h⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨t ≫ t,inferInstance,?_⟩
    rw [Function.iterate_succ_apply',Category.assoc,he,← Category.assoc,he,Category.assoc]

/-- An error supported on the invertible part for the first operator
preserves the inclusion of its separated summand into the second one. -/
theorem bigJFixed_spectral_inclusion {a b c : A ⟶ A} (h : a ≫ (b - a) = (b - a) ≫ c)
    [IsIso c] (n : ℕ) {Y : C} (P : Retract X A) (Q : Retract Y A)
    (hp : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] a) P)
    (hq : bigJFixed_spectral_retract ((fun v : A ⟶ A => v ≫ v)^[n] b) Q) :
    P.i ≫ Q.r ≫ Q.i = P.i := by
  obtain ⟨hi,_,_⟩ := (bigJFixed_spectral_retract_iff ..).mp hp
  obtain ⟨hj,_,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp hq
  have he := bigJFixed_spectral_vanish h n P.i hi
  have aux : ∀ (m : ℕ) (j : X ⟶ A), j ≫ (b - a) = 0 →
      j ≫ (fun v : A ⟶ A => v ≫ v)^[m] b = j ≫ (fun v : A ⟶ A => v ≫ v)^[m] a ∧
      (j ≫ (fun v : A ⟶ A => v ≫ v)^[m] a) ≫ (b - a) = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj'
      exact ⟨sub_eq_zero.mp (by rw [← Preadditive.comp_sub]; exact hj'),
        by rw [Function.iterate_zero_apply,Category.assoc,h,← Category.assoc,hj',zero_comp]⟩
    | succ m ih =>
      intro j hj'
      obtain ⟨e,d⟩ := ih j hj'
      obtain ⟨e',d'⟩ := ih _ d
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        ← Category.assoc,← Category.assoc,e]
      exact ⟨e',d'⟩
  have hk := (aux n P.i he).1.trans hi
  apply (cancel_mono ((fun v : A ⟶ A => v ≫ v)^[n] b + Q.r ≫ Q.i)).mp
  simp only [Category.assoc,Preadditive.comp_add,hj,hk,comp_zero,zero_add,Q.retract_assoc]

end HodgeAtoms.Stack
