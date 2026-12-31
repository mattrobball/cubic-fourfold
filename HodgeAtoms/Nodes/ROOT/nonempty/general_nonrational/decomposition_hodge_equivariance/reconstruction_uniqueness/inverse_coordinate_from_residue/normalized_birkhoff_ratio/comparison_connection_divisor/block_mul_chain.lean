module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section
namespace HodgeAtoms
open scoped BigOperators

/-- A block diagonal operator acts separately on each center copy and on the base.
Diagonal row weights and a ring endomorphism preserve this decomposition. -/
@[blueprint "HodgeAtoms.comparison_block_mul_chain"]
theorem comparison_block_mul_chain {RW IX : Type} [Ring RW] {ιZ : ℕ → Type}
    {r nX nZ : ℕ} [Fintype (IX ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [DecidableEq (IX ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    (eX : IX ≃ Fin nX) (eZ : (Σ q, ιZ q) ≃ Fin nZ) (σ : RW →+* RW) :
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let blockMat (AX : Matrix (Fin nX) (Fin nX) RW) (AZ : Fin (r - 1) → Matrix (Fin nZ) (Fin nZ) RW) :
        Matrix K K RW := fun i j =>
      match i, j with
      | .inl ix, .inl jx => AX (eX ix) (eX jx)
      | .inr ⟨q1, t1, i1⟩, .inr ⟨q2, t2, i2⟩ =>
        if t1 = t2 then AZ t1 (eZ ⟨q1, i1⟩) (eZ ⟨q2, i2⟩) else 0
      | _, _ => 0
    let X := Matrix (Fin nX) (Fin nX) RW
    let Z := Matrix (Fin nZ) (Fin nZ) RW
    (∀ (AX : X) (AZ : Fin (r - 1) → Z) (U : Matrix K K RW) (i : IX) (j : K),
      (blockMat AX AZ * U) (.inl i) j =
        (AX * (show Matrix (Fin nX) K RW from fun k j' => U (.inl (eX.symm k)) j')) (eX i) j) ∧
    (∀ (AX : X) (AZ : Fin (r - 1) → Z) (U : Matrix K K RW)
        (t : Fin (r - 1)) (i : IZ) (j : K),
      (blockMat AX AZ * U) (.inr ⟨i.1, t, i.2⟩) j =
        (AZ t * (show Matrix (Fin nZ) K RW from fun k j' =>
          U (.inr ⟨(eZ.symm k).1, t, (eZ.symm k).2⟩) j')) (eZ i) j) ∧
    ∀ (AX BX : X) (AZ BZ : Fin (r-1) → Z) (MX : K → X) (MZ : Fin (r-1) → K → Z)
      (cX : K → IX → RW) (cZ : K → IZ → RW),
      AX.map σ + ∑ a, Matrix.diagonal (fun o => cX a (eX.symm o)) * (MX a).map σ = BX →
      (∀ t, (AZ t).map σ + ∑ a, Matrix.diagonal (fun o => cZ a (eZ.symm o)) * (MZ t a).map σ = BZ t) →
      (blockMat AX AZ).map σ + ∑ a,
        Matrix.diagonal (Sum.elim (cX a) (fun i => cZ a ⟨i.1,i.2.2⟩)) *
          (blockMat (MX a) (fun t => MZ t a)).map σ = blockMat BX BZ := by
  intro IZ K blockMat X Z
  refine ⟨?_, ?_, ?_⟩
  · intro AX AZ U i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective (fun o => (Sum.inl (eX.symm o) : K))
      (Sum.inl_injective.comp eX.symm.injective) _ _ ?_ ?_
    · rintro (x|⟨q,t,z⟩) hx
      · exact False.elim (hx ⟨eX x, by simp⟩)
      · exact zero_mul _
    · intro o
      simp [blockMat]
  · intro AX AZ U t i j
    let emb : Fin nZ → K := fun k => .inr ⟨(eZ.symm k).1,t,(eZ.symm k).2⟩
    have hinj : Function.Injective emb := by
      intro x y h
      apply eZ.symm.injective
      exact congrArg (fun z : Σ q, Fin (r-1) × ιZ q => (⟨z.1,z.2.2⟩ : IZ)) (Sum.inr.inj h)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective emb hinj _ _ ?_ ?_
    · rintro (x|⟨q,s,z⟩) hx
      · exact zero_mul _
      · have ht : t ≠ s := fun h => hx ⟨eZ ⟨q,z⟩, by subst s; unfold emb; rw [eZ.symm_apply_apply]⟩
        simp [blockMat, ht]
    · intro o
      simp [blockMat, emb]
  · intro AX BX AZ BZ MX MZ cX cZ hX hZ
    have hm : ∀ A B i j, ((blockMat A B).map σ) i j = σ (blockMat A B i j) := fun _ _ _ _ => rfl
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_mul, hm]
    rcases i with i|⟨q,t,i⟩ <;> rcases j with j|⟨q',t',j⟩
    · have h := congrArg (fun A : X => A (eX i) (eX j)) hX
      simpa [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_mul, blockMat] using h
    · simp [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_mul, blockMat]
    · simp [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_mul, blockMat]
    · by_cases ht : t = t'
      · subst t'
        have h := congrArg (fun A : Z => A (eZ ⟨q,i⟩) (eZ ⟨q',j⟩)) (hZ t)
        simpa [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_mul, blockMat] using h
      · simp [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_mul, blockMat, ht]

end HodgeAtoms
