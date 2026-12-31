module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api

public section

namespace HodgeAtoms

/-- An algebra homomorphism carries an additive inverse of a product to the product of the images,
with the opposite scalar. -/
theorem algHom_eq_neg_mul_of_add_eq_zero {R Q : Type*} [Semiring R] [Semiring Q] [Algebra ℂ R]
    [Algebra ℂ Q] (φ : R →ₐ[ℂ] Q) (u p w : R) (n : ℤ) (x v : Q) (h : u + p * w = 0)
    (h₁ : φ p = (n : ℂ) • x) (h₂ : φ w = v) :
    φ u = algebraMap ℂ Q ((-n : ℤ) : ℂ) * x * v := by
  have h3 : φ u + algebraMap ℂ Q (n : ℂ) * x * v = 0 := by
    rw [← Algebra.smul_def, ← h₁, ← h₂, ← map_mul, ← map_add, h, map_zero]
  have h4 : algebraMap ℂ Q ((-n : ℤ) : ℂ) * x * v + algebraMap ℂ Q (n : ℂ) * x * v = 0 := by
    rw [← add_mul, ← add_mul, ← map_add, Int.cast_neg, neg_add_cancel, map_zero, zero_mul,
      zero_mul]
  calc φ u = φ u + (algebraMap ℂ Q ((-n : ℤ) : ℂ) * x * v + algebraMap ℂ Q (n : ℂ) * x * v) := by
        rw [h4, add_zero]
    _ = (φ u + algebraMap ℂ Q (n : ℂ) * x * v) + algebraMap ℂ Q ((-n : ℤ) : ℂ) * x * v := by
        rw [add_comm (algebraMap ℂ Q ((-n : ℤ) : ℂ) * x * v), add_assoc]
    _ = _ := by rw [h3, zero_add]

/-- The class pushed forward from the fibre at infinity and restricted back to that fibre cancels
the product with the loop parameter. -/
theorem seidelGysinInfinity_restrictInfinity_add (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (a : SeidelFibreCohomology k Y) :
    seidelRestrictInfinity k Y (seidelGysinInfinity k Y a) + seidelFibreLoopParameter k Y * a =
      0 := by
  rw [seidelGysinInfinity_restrictInfinity]
  exact neg_add_cancel _

end HodgeAtoms
