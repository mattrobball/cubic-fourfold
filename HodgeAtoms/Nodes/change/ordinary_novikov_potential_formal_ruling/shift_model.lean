module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms.FormalRuling

open Finsupp

variable {I B : Type*} [Ring B]

/-- The shift model for a tangent column system `T`: the forward shift `Z` on finite
inputs, the loop shift `z`, and the shifted family `M` of loops. -/
theorem finiteLoop_shift_model
    (T : (ℕ × I →₀ B) →ₗ[B] (ℤ → I → B)) :
    ∃ (Z : (ℕ × I →₀ B) →ₗ[B] (ℕ × I →₀ B))
      (z : (ℤ → I → B) →ₗ[B] (ℤ → I → B))
      (M : (ℕ × I →₀ B) →ₗ[B] (ℤ → I → B)),
      (∀ (k : ℕ) (a : I),
        Z (single (k, a) (1 : B)) = single (k + 1, a) (1 : B)) ∧
      (∀ (w : ℤ → I → B) (n : ℤ) (b : I), z w n b = w (n - 1) b) ∧
      (∀ (k : ℕ) (a : I) (n : ℤ) (b : I),
        M (single (k, a) (1 : B)) n b =
          T (single (0, a) (1 : B)) (n - (k : ℤ)) b) ∧
      (∀ v : ℕ × I →₀ B, M (Z v) = z (M v)) ∧
      (∀ (a : I),
        M (single (0, a) (1 : B)) = T (single (0, a) (1 : B))) := by
  let Z : (ℕ × I →₀ B) →ₗ[B] (ℕ × I →₀ B) :=
    Finsupp.linearCombination B
      (fun x : ℕ × I => single (x.1 + 1, x.2) (1 : B))
  let z : (ℤ → I → B) →ₗ[B] (ℤ → I → B) :=
    { toFun := fun w n b => w (n - 1) b
      map_add' := by
        intro w v
        funext n b
        rfl
      map_smul' := by
        intro c w
        funext n b
        rfl }
  let M : (ℕ × I →₀ B) →ₗ[B] (ℤ → I → B) :=
    Finsupp.linearCombination B
      (fun x : ℕ × I =>
        fun n : ℤ => T (single (0, x.2) (1 : B)) (n - (x.1 : ℤ)))
  have hZ : ∀ (k : ℕ) (a : I),
      Z (single (k, a) (1 : B)) = single (k + 1, a) (1 : B) := by
    intro k a
    simp only [Z, Finsupp.linearCombination_single, one_smul]
  have hz : ∀ (w : ℤ → I → B) (n : ℤ) (b : I),
      z w n b = w (n - 1) b := by
    intro w n b
    rfl
  have hMgen : ∀ (k : ℕ) (a : I) (n : ℤ) (b : I),
      M (single (k, a) (1 : B)) n b =
        T (single (0, a) (1 : B)) (n - (k : ℤ)) b := by
    intro k a n b
    simp only [M, Finsupp.linearCombination_single, one_smul]
  have hM0 : ∀ (a : I),
      M (single (0, a) (1 : B)) = T (single (0, a) (1 : B)) := by
    intro a
    funext n b
    rw [hMgen 0 a n b]
    simp
  have hshift : ∀ v : ℕ × I →₀ B, M (Z v) = z (M v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add]
      rw [hf, hg]
    | single x c =>
      obtain ⟨k, a⟩ := x
      have hstep : M (Z (single (k, a) (1 : B))) =
          z (M (single (k, a) (1 : B))) := by
        rw [hZ k a]
        funext n b
        rw [hMgen (k + 1) a n b, hz (M (single (k, a) (1 : B))) n b,
          hMgen k a (n - 1) b]
        have hint : n - (((k + 1 : ℕ)) : ℤ) = (n - 1) - (k : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [hint]
      rw [← Finsupp.smul_single_one (k, a) c]
      simp only [map_smul]
      rw [hstep]
  exact ⟨Z, z, M, hZ, hz, hMgen, hshift, hM0⟩

end HodgeAtoms.FormalRuling
