module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
Transport of the quotient of two invertible endomorphisms along a ring isomorphism and a change of the
index set.
-/

public noncomputable section

open scoped BigOperators

set_option quotPrecheck false

namespace HodgeAtoms

/-- Let `A` and `B` be invertible endomorphisms of a free module. Along a ring isomorphism `e` and a
bijection `ι` of the index sets, `B * A⁻¹` becomes a linear equivalence that sends the columns of `A`
to the columns of `B`. -/
theorem exists_linearEquiv_of_isUnit_columns {R R' K K' : Type} [Ring R] [Ring R'] [Fintype K]
    [DecidableEq K] (e : R ≃+* R') (ι : K ≃ K') (A B : Module.End R (K → R))
    (hA : IsUnit A) (hB : IsUnit B) :
    ∃ Ψ : (K' → R') ≃ₗ[R'] (K' → R'),
      (∀ j, Ψ (fun i => e (A (Pi.single j 1) (ι.symm i))) =
        fun i => e (B (Pi.single j 1) (ι.symm i))) ∧
      ∀ v i, Ψ v i = e ((B * Ring.inverse A) (fun k => e.symm (v (ι k))) (ι.symm i)) := by
  let P : Module.End R (K → R) := B * Ring.inverse A
  let Q : Module.End R (K → R) := A * Ring.inverse B
  have hP_def : P = B * Ring.inverse A := rfl
  have hQ_def : Q = A * Ring.inverse B := rfl
  have hcancelInvMulA : ∀ x : K → R, Ring.inverse A (A x) = x := by
    intro x
    rw [← Module.End.mul_apply, Ring.inverse_mul_cancel A hA]
    exact Module.End.one_apply x
  have hcancelMulInvA : ∀ x : K → R, A (Ring.inverse A x) = x := by
    intro x
    rw [← Module.End.mul_apply, Ring.mul_inverse_cancel A hA]
    exact Module.End.one_apply x
  have hcancelInvMulB : ∀ x : K → R, Ring.inverse B (B x) = x := by
    intro x
    rw [← Module.End.mul_apply, Ring.inverse_mul_cancel B hB]
    exact Module.End.one_apply x
  have hcancelMulInvB : ∀ x : K → R, B (Ring.inverse B x) = x := by
    intro x
    rw [← Module.End.mul_apply, Ring.mul_inverse_cancel B hB]
    exact Module.End.one_apply x
  have hPQ : P * Q = 1 := by
    apply LinearMap.ext
    intro x
    simp only [hP_def, hQ_def, Module.End.mul_apply, Module.End.one_apply]
    rw [hcancelInvMulA (Ring.inverse B x), hcancelMulInvB x]
  have hQP : Q * P = 1 := by
    apply LinearMap.ext
    intro x
    simp only [hQ_def, hP_def, Module.End.mul_apply, Module.End.one_apply]
    rw [hcancelInvMulB (Ring.inverse A x), hcancelMulInvA x]
  have hPQ_apply : ∀ x : K → R, P (Q x) = x := by
    intro x
    change (P * Q) x = x
    rw [hPQ, Module.End.one_apply]
  have hQP_apply : ∀ x : K → R, Q (P x) = x := by
    intro x
    change (Q * P) x = x
    rw [hQP, Module.End.one_apply]
  have hPA : ∀ x : K → R, P (A x) = B x := by
    intro x
    change B (Ring.inverse A (A x)) = B x
    rw [hcancelInvMulA x]
  let S : (K' → R') → (K → R) := fun v k => e.symm (v (ι k))
  have hS_add : ∀ v w : K' → R', S (v + w) = S v + S w := by
    intro v w
    funext k
    simp only [S, Pi.add_apply]
    exact RingEquiv.map_add e.symm (v (ι k)) (w (ι k))
  have hS_smul : ∀ (r' : R') (v : K' → R'),
      S (r' • v) = e.symm r' • S v := by
    intro r' v
    funext k
    simp only [S, Pi.smul_apply, smul_eq_mul]
    exact RingEquiv.map_mul e.symm r' (v (ι k))
  let ψ : (K' → R') →ₗ[R'] (K' → R') :=
    { toFun := fun v i => e (P (S v) (ι.symm i))
      map_add' := by
        intro v w
        funext i
        change e (P (S (v + w)) (ι.symm i)) =
          e (P (S v) (ι.symm i)) + e (P (S w) (ι.symm i))
        rw [hS_add v w, LinearMap.map_add P (S v) (S w), Pi.add_apply,
          RingEquiv.map_add e]
      map_smul' := by
        intro r' v
        funext i
        change e (P (S (r' • v)) (ι.symm i)) =
          r' * e (P (S v) (ι.symm i))
        rw [hS_smul r' v, LinearMap.map_smul P (e.symm r') (S v), Pi.smul_apply,
          smul_eq_mul, RingEquiv.map_mul e, RingEquiv.apply_symm_apply] }
  let G : (K' → R') → (K' → R') := fun v i => e (Q (S v) (ι.symm i))
  have hSψ : ∀ v : K' → R', S (ψ v) = P (S v) := by
    intro v
    funext k
    change e.symm (e (P (S v) (ι.symm (ι k)))) = P (S v) k
    rw [ι.symm_apply_apply, RingEquiv.symm_apply_apply]
  have hSG : ∀ v : K' → R', S (G v) = Q (S v) := by
    intro v
    funext k
    change e.symm (e (Q (S v) (ι.symm (ι k)))) = Q (S v) k
    rw [ι.symm_apply_apply, RingEquiv.symm_apply_apply]
  have hSeval : ∀ (w : K' → R') (i : K'), e (S w (ι.symm i)) = w i := by
    intro w i
    change e (e.symm (w (ι (ι.symm i)))) = w i
    rw [ι.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hleft : Function.LeftInverse G (⇑ψ) := by
    intro v
    funext i
    change e (Q (S (ψ v)) (ι.symm i)) = v i
    rw [hSψ v, hQP_apply (S v), hSeval v i]
  have hright : Function.RightInverse G (⇑ψ) := by
    intro v
    funext i
    change e (P (S (G v)) (ι.symm i)) = v i
    rw [hSG v, hPQ_apply (S v), hSeval v i]
  have hbij : Function.Bijective (⇑ψ) := ⟨hleft.injective, hright.surjective⟩
  have hScol : ∀ j : K,
      S (fun i' => e (A (Pi.single j 1) (ι.symm i'))) = A (Pi.single j 1) := by
    intro j
    funext k
    change e.symm (e (A (Pi.single j 1) (ι.symm (ι k)))) =
      A (Pi.single j 1) k
    rw [ι.symm_apply_apply, RingEquiv.symm_apply_apply]
  have hcol : ∀ j : K,
      ψ (fun i' => e (A (Pi.single j 1) (ι.symm i'))) =
        fun i' => e (B (Pi.single j 1) (ι.symm i')) := by
    intro j
    funext i
    change e (P (S (fun i' => e (A (Pi.single j 1) (ι.symm i')))) (ι.symm i)) =
      e (B (Pi.single j 1) (ι.symm i))
    rw [hScol j, hPA (Pi.single j 1)]
  refine ⟨LinearEquiv.ofBijective ψ hbij, ?_, ?_⟩
  · intro j
    funext i
    rw [LinearEquiv.ofBijective_apply]
    exact congrFun (hcol j) i
  · intro v i
    rw [LinearEquiv.ofBijective_apply]
    change e (P (S v) (ι.symm i)) =
      e ((B * Ring.inverse A) (fun k => e.symm (v (ι k))) (ι.symm i))
    rfl

end HodgeAtoms
