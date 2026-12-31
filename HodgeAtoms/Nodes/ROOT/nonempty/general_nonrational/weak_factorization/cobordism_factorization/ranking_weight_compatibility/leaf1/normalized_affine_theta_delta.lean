module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The coproduct comparison for the iterated tensor comparison `Θ`: if `Θ`
satisfies the pure-tensor scalar law and `scalM` agrees on monomials with the
product of the two projection scalars, then `Θ (s ⊗ Δz) = scalM z • σ s`. -/
@[blueprint "normalized_affine_theta_delta"]
theorem normalizedAffineThetaDelta {R : Type} [CommRing R]
    {X : Type} [CommGroup X]
    {A : Type} [CommRing A]
    {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module A N]
    (Θ : (M ⊗[R] (MonoidAlgebra R X ⊗[R] MonoidAlgebra R X)) → N)
    (hΘzero : Θ 0 = 0)
    (hΘadd : ∀ x y, Θ (x + y) = Θ x + Θ y)
    (σ : M → N)
    (scal1 scal2 scalM : MonoidAlgebra R X → A)
    (hscalMzero : scalM 0 = 0)
    (hscalMadd : ∀ x y, scalM (x + y) = scalM x + scalM y)
    (hΘpure : ∀ (s : M) (a b : MonoidAlgebra R X),
      Θ (s ⊗ₜ[R] (a ⊗ₜ[R] b)) = scal1 b • scal2 a • σ s)
    (hscal : ∀ (χ : X) (r : R),
      scalM (MonoidAlgebra.single χ r) =
        scal1 (MonoidAlgebra.single χ r) * scal2 (MonoidAlgebra.single χ 1))
    (s : M) (z : MonoidAlgebra R X) :
    Θ (s ⊗ₜ[R] Coalgebra.comul z) = scalM z • σ s := by
  induction z using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, TensorProduct.tmul_zero, hΘzero, hscalMzero, zero_smul]
  | add x y hx hy =>
    rw [map_add, TensorProduct.tmul_add, hΘadd, hx, hy, hscalMadd, add_smul]
  | single χ r =>
    have hΔ : Coalgebra.comul (MonoidAlgebra.single χ r) =
        MonoidAlgebra.single χ 1 ⊗ₜ[R] MonoidAlgebra.single χ r := by
      simp [MonoidAlgebra.comul_single]
    rw [hΔ, hΘpure, hscal χ r]
    exact (mul_smul _ _ _).symm

end HodgeAtoms
