module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basic

public section

namespace HodgeAtoms

/-- Transport the two evaluated arrays to one output block in the original bases.
The rows selected by `ι` form a block of `U`. The matrix `B` gives its coordinates
in the output basis and `C` expresses the input basis in the reconstructed basis. -/
theorem reconstructed_block_change_of_basis
    {R T : Type*} [CommRing R] [Ring T] [Algebra R T]
    {K I J L : Type*} [Fintype K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype L]
    (σ : T →ₐ[R] T) (U : Matrix K K R) (hu : IsUnit U)
    (A : Matrix I I R) (M : Matrix J J R) (N : Matrix L L R)
    (ι : I → K) (hι : ∀ i (x : K → T), ∑ k, U (ι i) k • x k = ∑ s, A i s • x (ι s))
    (B : Matrix L I R) (C : Matrix K J R) (hb : B * A = N * B) (hc : C * M = U * C)
    (t : K → T) (P : K → K → T)
    (ht : ∀ i, σ (t i) = ∑ j, U i j • t j)
    (hp : ∀ i j, σ (P i j) = ∑ l, Ring.inverse U l j • ∑ r, U i r • P r l) :
    let τ (i : L) := ∑ s, B i s • t (ι s)
    let E (i : L) (a : J) := ∑ b, C b a • ∑ s, B i s • P (ι s) b
    (∀ i, σ (τ i) = ∑ j, N i j • τ j) ∧
      ∀ i a, ∑ j, M j a • σ (E i j) = ∑ k, N i k • E k a := by
  intro τ E
  have left (i : L) (x : K → T) :
      ∑ s, B i s • ∑ j, U (ι s) j • x j =
        ∑ k, N i k • ∑ s, B k s • x (ι s) := by
    simp_rw [hι _ x, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k s => (N i k * B k s) • x (ι s))]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hb]
  constructor
  · intro i
    simp only [τ, map_sum, map_smul, ht]
    exact left i t
  have col (i a : K) : ∑ j, U j a • σ (P i j) = ∑ k, U i k • P k a := by
    let y (l : K) := ∑ k, U i k • P k l
    simp_rw [hp]
    change ∑ j, U j a • ∑ l, Ring.inverse U l j • y l = y a
    trans ∑ l, (Ring.inverse U * U) l a • y l
    · simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm]
    · simp [Ring.inverse_mul_cancel U hu, Matrix.one_apply]
  intro i a
  let y (j : K) := ∑ s, B i s • P (ι s) j
  have hy (b : K) : ∑ j, U j b • σ (y j) = ∑ k, N i k • ∑ s, B k s • P (ι s) b := by
    conv_lhs => simp only [y, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (left i (fun k => P k b))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← col, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  change ∑ j, M j a • σ (∑ b, C b j • y b) = _
  calc
    _ = ∑ b, (C * M) b a • σ (y b) := by
      simp only [map_sum, map_smul, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul,
        smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm]
    _ = ∑ b, C b a • ∑ j, U j b • σ (y j) := by
      rw [hc]
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm]
    _ = _ := by
      simp_rw [hy]
      dsimp only [E]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _

end HodgeAtoms
