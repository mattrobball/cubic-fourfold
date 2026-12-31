module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.row_change
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

public section

open scoped Classical
namespace HodgeAtoms

/-- Separate the base and center rows, then apply the two invertible
changes of basis, using the same center change on each branch. -/
theorem bijective_of_iritani_block_change
    {K L X Z I J B S : Type} [Fintype K] [Fintype L] [Fintype X] [Fintype Z]
    [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq X] [DecidableEq Z]
    [DecidableEq I] [DecidableEq J] [CommRing S] [Algebra ℂ S]
    (M : Matrix K K S) (hM : IsUnit M) (i : K ≃ L) (e : (X ⊕ (B × Z)) ≃ K)
    (P : Matrix I X ℂ) (P' : Matrix X I ℂ) (hp : P * P' = 1) (hp' : P' * P = 1)
    (Q : Matrix J Z ℂ) (Q' : Matrix Z J ℂ) (hq : Q * Q' = 1) (hq' : Q' * Q = 1)
    (A : I → L → S) (C : B → J → L → S)
    (ha : ∀ l β, A l (i β) = ∑ x, P l x • M (e (.inl x)) β)
    (hc : ∀ b l β, C b l (i β) = ∑ y, Q l y • M (e (.inr (b,y))) β) :
    Function.Bijective fun v : L → S =>
      ((fun l => ∑ α, A l α * v α), (fun b l => ∑ α, C b l α * v α)) := by
  let R (v : L → S) (k : K) := ∑ α, M k (i.symm α) * v α
  have hr : Function.Bijective R := by
    refine bijective_of_row_column_change (1 : Matrix K K ℂ) 1 (Matrix.one_mul _)
      (Matrix.one_mul _) M hM i (fun k α => M k (i.symm α)) ?_
    intro k β
    simp [Matrix.one_apply]
  have changeRows {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      (T : Matrix U V ℂ) (T' : Matrix V U ℂ) (h : T * T' = 1) (h' : T' * T = 1) :
      Function.Bijective fun w : V → S => fun l => ∑ a, T l a • w a := by
    have h₁ := bijective_of_row_column_change T T' h h' (1 : Matrix V V S) isUnit_one
      (Equiv.refl V) (fun l a => T l a • (1 : S)) (by
        intro l β
        simp [Matrix.one_apply])
    simpa only [smul_mul_assoc, one_mul] using h₁
  let ex := Equiv.ofBijective _ (changeRows P P' hp hp')
  let ez := Equiv.ofBijective _ (changeRows Q Q' hq hq')
  let splitRows : (K → S) ≃ (X → S) × (B → Z → S) :=
    (Equiv.arrowCongr e.symm (Equiv.refl S)).trans
      ((Equiv.sumArrowEquivProdArrow X (B × Z) S).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.curry B Z S)))
  let rows := splitRows.trans (Equiv.prodCongr ex (Equiv.piCongrRight fun _ : B => ez))
  have calcRow {U : Type} [Fintype U] (p : U → ℂ) (f : U → K) (a : L → S)
      (h : ∀ β, a (i β) = ∑ x, p x • M (f x) β) (v : L → S) :
      (∑ α, a α * v α) = ∑ x, p x • R v (f x) := by
    have ha' (α : L) : a α = ∑ x, p x • M (f x) (i.symm α) := by
      simpa using h (i.symm α)
    simp only [ha', Finset.sum_mul, smul_mul_assoc, R, Finset.smul_sum]
    exact Finset.sum_comm
  have he : (fun v : L → S =>
      ((fun l => ∑ α, A l α * v α), (fun b l => ∑ α, C b l α * v α))) = rows ∘ R := by
    funext v
    exact Prod.ext (funext fun l => calcRow (P l) (fun x => e (.inl x)) (A l) (ha l) v)
      (funext fun b => funext fun l =>
        calcRow (Q l) (fun y => e (.inr (b,y))) (C b l) (hc b l) v)
  rw [he]
  exact rows.bijective.comp hr

end HodgeAtoms
