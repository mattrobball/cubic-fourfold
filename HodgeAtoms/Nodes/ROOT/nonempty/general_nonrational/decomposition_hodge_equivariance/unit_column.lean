module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs

public section
namespace HodgeAtoms

/-- A distinguished column equal to the corresponding standard vector fixes
the scalar lift of the distinguished basis vector's coordinates. -/
theorem mulVec_lift_repr_of_fixed_column
    {K A B R : Type*} [Fintype K] [DecidableEq K] [Semiring A]
    [AddCommMonoid B] [Module A B] [Semiring R]
    (b : Module.Basis K A B) (k : K) (v : B) (hb : b k = v)
    (U : Matrix K K A) (hU : ∀ i, U i k = if i = k then 1 else 0)
    (f : A → R) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (U.map f).mulVec (fun i => f (b.repr v i)) = fun i => f (b.repr v i) := by
  have hv : (fun i => f (b.repr v i)) = Pi.single k (1 : R) := by
    funext i
    rw [← hb, b.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases h : i = k
    · subst i
      simp only [↓reduceIte, hf1]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), hf0]
  rw [hv, Matrix.mulVec_single_one]
  funext i
  change f (U i k) = _
  rw [hU, Pi.single_apply]
  split <;> assumption

end HodgeAtoms
