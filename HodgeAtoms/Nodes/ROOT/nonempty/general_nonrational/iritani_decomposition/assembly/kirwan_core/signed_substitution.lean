module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.signed_transpose
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace HodgeAtoms

/-- After substitution, the ratio of the signed column matrices is the signed action matrix. -/
theorem signedComparison_cancel {R K L B : Type*} [Ring R] [Ring B] [Ring L] [Fintype K] [DecidableEq K]
    (𝒜 : ZMod 2 → AddSubgroup R)
    (hcomm : ∀ (s t : ZMod 2) (x y : R), x ∈ 𝒜 s → y ∈ 𝒜 t →
      y * x = (-1) ^ (s.val * t.val) * (x * y))
    (p : K → ZMod 2) (u φ E : K → K → R)
    (hu : ∀ a j, u a j ∈ 𝒜 (p a + p j)) (hE : ∀ i j, E i j ∈ 𝒜 (p i + p j))
    (h : ∀ a i, ∑ j, u a j * E i j = φ a i)
    (f : L →+* B) (ρ : R →+* B) (A Φ : Matrix K K L) (hA : IsUnit A)
    (h₁ : ∀ i a, f (A i a) = (-1) ^ ((p a + p i).val * (p i).val) * ρ (u a i))
    (h₂ : ∀ i a, f (Φ i a) = (-1) ^ ((p a + p i).val * (p i).val) * ρ (φ a i))
    (i j : K) :
    f ((Φ * Ring.inverse A) i j) = (-1) ^ ((p i + p j).val * (p i).val) * ρ (E i j) := by
  let T : Matrix K K B := Matrix.of fun i j =>
    (-1) ^ ((p i + p j).val * (p i).val) * ρ (E i j)
  have hΦ : f.mapMatrix Φ = T * f.mapMatrix A := by
    ext b a
    rw [Matrix.mul_apply]
    change f (Φ b a) = ∑ k, T b k * f (A k a)
    simp only [h₂, h₁]
    have he := congrArg ρ (signedTranspose_mul 𝒜 hcomm p u φ E hu hE h b a)
    simp only [map_mul, map_pow, map_neg, map_one, map_sum] at he
    exact he
  have he : f.mapMatrix (Φ * Ring.inverse A) = T := by
    rw [map_mul, hΦ, mul_assoc, ← map_mul, Ring.mul_inverse_cancel A hA, map_one, mul_one]
  exact congrArg (fun M : Matrix K K B => M i j) he

end HodgeAtoms
