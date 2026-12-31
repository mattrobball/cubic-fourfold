module
public import Mathlib.LinearAlgebra.Prod
public section
namespace HodgeAtoms.Stack

/-- A change in the two sets of coordinates which fixes the obstruction
coordinates comes from an ambient tangent. The minus sign is the one in
the conormal component of the projection to differentials. -/
theorem regularSpecialization_tangentFactor
    {R A B N D F : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup N] [Module R N]
    [AddCommGroup D] [Module R D] [AddCommGroup F] [Module R F]
    (δ : A →ₗ[R] B) (u : A →ₗ[R] N) (σ : D →ₗ[R] B × N)
    (g : B × N →ₗ[R] D) (surj : Function.Surjective ((δ.prod u).coprod σ))
    (kill : ∀ a, g (δ a, u a) = 0) (split : g.comp σ = LinearMap.id)
    (α : B →ₗ[R] F) (β : N →ₗ[R] F) (fixed : ∀ a, α (δ a) + β (u a) = 0) :
    ∃ t : D →ₗ[R] F, (∀ y, t (-g (0,y)) = β y) ∧ ∀ b, t (g (b,0)) = -α b := by
  let L := α.coprod β
  have fac (x : B × N) : L (σ (g x)) = L x := by
    obtain ⟨⟨a,d⟩, rfl⟩ := surj x
    change L (σ (g ((δ a, u a) + σ d))) = L ((δ a, u a) + σ d)
    have h : g (σ d) = d := DFunLike.congr_fun split d
    have k : L (δ a, u a) = 0 := fixed a
    rw [map_add g, kill, zero_add, h, map_add L, k, zero_add]
  refine ⟨-(L.comp σ), fun y => ?_, fun b => ?_⟩
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg, fac]
    simp [L]
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, fac]
    simp [L]

end HodgeAtoms.Stack
