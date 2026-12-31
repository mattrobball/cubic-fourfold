module
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.Data.Finsupp.Basic
public section
namespace HodgeAtoms

/-- Reindex an integer weight by the negative character of its dual.
The tower negates this index again when forming the Euler operator. -/
theorem bigJFixed_central_character {W : Finset ℤ} (hw : 0 ∉ W)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0) :
    let κ := fun a : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • χ))
    Function.Injective κ ∧ (∀ a, κ a ≠ 0) ∧
      ∀ a, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1))
        (-(κ a)) = a.val • χ := by
  intro κ
  obtain ⟨i,hi⟩ : ∃ i, χ i ≠ 0 := by
    by_contra! h
    exact hχ (Finsupp.ext h)
  have h (a : W) : κ a i.down = -(a.val * χ i) := by
    change Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding i) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨fun a b e => ?_,fun a e => ?_,fun a => ?_⟩
  · have g := congrArg (fun v : Fin 1 →₀ ℤ => v i.down) e
    rw [h,h,neg_inj] at g
    exact Subtype.ext (mul_right_cancel₀ hi g)
  · have g := h a
    rw [e,Finsupp.zero_apply,eq_comm,neg_eq_zero] at g
    exact hw ((mul_eq_zero.mp g).resolve_right hi ▸ a.property)
  · apply Finsupp.ext
    intro j
    obtain ⟨j⟩ := j
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding j) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply]
    change -Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding (ULift.up j)) = _
    rw [Finsupp.embDomain_apply_self, Finsupp.neg_apply, neg_neg]
end HodgeAtoms
