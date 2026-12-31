module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Rows to columns with the Koszul sign. Let `R` be a ring with a parity grading in which odd
elements anticommute. If `∑ j, u a j * E i j = φ a i` for matrices whose entries `(a, j)` have
parity `p a + p j`, then the signed transposes satisfy `φˢ = Eˢ * uˢ`, where the sign of the entry
of a row vector in place `j` moves the entry past a class of parity `p j`. -/
theorem signedTranspose_mul {R K : Type*} [Ring R] [Fintype K]
    (𝒜 : ZMod 2 → AddSubgroup R)
    (hcomm : ∀ (s t : ZMod 2) (x y : R), x ∈ 𝒜 s → y ∈ 𝒜 t →
      y * x = (-1) ^ (s.val * t.val) * (x * y))
    (p : K → ZMod 2) (u φ E : K → K → R)
    (hu : ∀ a j, u a j ∈ 𝒜 (p a + p j)) (hE : ∀ i j, E i j ∈ 𝒜 (p i + p j))
    (h : ∀ a i, ∑ j, u a j * E i j = φ a i) (i a : K) :
    (-1) ^ ((p a + p i).val * (p i).val) * φ a i =
      ∑ j, ((-1) ^ ((p i + p j).val * (p i).val) * E i j) *
        ((-1) ^ ((p a + p j).val * (p j).val) * u a j) := by
  have hs : ∀ a i j : ZMod 2, ((-1 : ℤ)) ^ ((a + i).val * i.val) =
      (-1) ^ ((i + j).val * i.val) * (-1) ^ ((a + j).val * j.val) *
        (-1) ^ ((a + j).val * (i + j).val) := by decide
  rw [← h a i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsR := congrArg (Int.cast : ℤ → R) (hs (p a) (p i) (p j))
  push_cast at hsR
  have hc (n : ℕ) (x : R) : x * (-1) ^ n = (-1) ^ n * x :=
    ((Commute.neg_one_left x).pow_left n).eq.symm
  calc (-1) ^ ((p a + p i).val * (p i).val) * (u a j * E i j)
      = (-1) ^ ((p i + p j).val * (p i).val) * (-1) ^ ((p a + p j).val * (p j).val) *
          ((-1) ^ ((p a + p j).val * (p i + p j).val) * (u a j * E i j)) := by
        rw [hsR]; simp only [mul_assoc]
    _ = (-1) ^ ((p i + p j).val * (p i).val) * (-1) ^ ((p a + p j).val * (p j).val) *
          (E i j * u a j) := by rw [hcomm _ _ _ _ (hu a j) (hE i j)]
    _ = _ := by
        rw [mul_assoc ((-1) ^ ((p i + p j).val * (p i).val)) (E i j), ← mul_assoc (E i j),
          hc _ (E i j)]
        simp only [mul_assoc]

end HodgeAtoms
