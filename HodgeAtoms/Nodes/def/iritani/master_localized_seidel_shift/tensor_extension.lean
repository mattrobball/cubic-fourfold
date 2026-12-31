module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Equiv

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- An additive operator with compatible scalar translation extends uniquely to the
tensor product, semilinearly for the specified translation of the larger algebra. -/
theorem existsUnique_semilinear_tensor_extension
    {K R S M : Type*} [CommSemiring K] [CommSemiring R] [CommSemiring S]
    [Algebra K S] [Algebra R S] [AddCommMonoid M] [Module R M]
    (σ : S ≃ₐ[K] S) (f : M →+ M)
    (compat : ∀ r : R, ∃ r' : R, σ (algebraMap R S r) = algebraMap R S r' ∧
      ∀ m, f (r • m) = r' • f m) :
    ∃! F : (S ⊗[R] M) →ₗ[K] (S ⊗[R] M),
      (∀ (a : S) v, F (a • v) = σ a • F v) ∧
      ∀ m, F ((1 : S) ⊗ₜ[R] m) = (1 : S) ⊗ₜ[R] f m := by
  let B : S →+ M →+ S ⊗[R] M :=
    { toFun := fun a =>
        { toFun := fun m => σ a ⊗ₜ[R] f m
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := by intro x y; rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by
        apply AddMonoidHom.ext
        intro m
        change σ 0 ⊗ₜ[R] f m = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := by
        intro a b
        apply AddMonoidHom.ext
        intro m
        change σ (a + b) ⊗ₜ[R] f m = σ a ⊗ₜ[R] f m + σ b ⊗ₜ[R] f m
        rw [map_add, TensorProduct.add_tmul] }
  have bal (r : R) (a : S) (m : M) : B (r • a) m = B a (r • m) := by
    obtain ⟨t, ht, hf⟩ := compat r
    change σ (r • a) ⊗ₜ[R] f m = σ a ⊗ₜ[R] f (r • m)
    rw [Algebra.smul_def, map_mul, ht, ← Algebra.smul_def, TensorProduct.smul_tmul, hf]
  let A := TensorProduct.liftAddHom B bal
  have pure (a : S) (m : M) : A (a ⊗ₜ[R] m) = σ a ⊗ₜ[R] f m :=
    TensorProduct.liftAddHom_tmul B bal a m
  have sem (a : S) (v : S ⊗[R] M) : A (a • v) = σ a • A v := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul b m =>
      rw [TensorProduct.smul_tmul', pure, pure, TensorProduct.smul_tmul', smul_eq_mul,
        map_mul, smul_eq_mul]
  let F : (S ⊗[R] M) →ₗ[K] (S ⊗[R] M) :=
    { A with
      map_smul' := by
        intro c v
        change A (c • v) = c • A v
        induction v using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
        | tmul b m =>
          rw [TensorProduct.smul_tmul', pure, pure, TensorProduct.smul_tmul', map_smul] }
  refine ⟨F, ⟨sem, fun m => ?_⟩, ?_⟩
  · change A ((1 : S) ⊗ₜ[R] m) = (1 : S) ⊗ₜ[R] f m
    rw [pure, map_one]
  · rintro G ⟨hg, h1⟩
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a m =>
      change G (a ⊗ₜ[R] m) = A (a ⊗ₜ[R] m)
      have ha : a ⊗ₜ[R] m = a • ((1 : S) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [pure, ha, hg, h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end HodgeAtoms
