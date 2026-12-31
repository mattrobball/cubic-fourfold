module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Field.Basic

public section

namespace HodgeAtoms

/-- The linear-algebra step of the blow-up formula. Suppose `φ : A → B` is injective, the square
`j ∘ φ = π ∘ ι` commutes, every `y` with `j y` in the image of `π` lies in the image of `φ`, the
map `(γ, c) ↦ π γ + Q c` from `Z × C` to `D` is bijective, and `j (S c) = s • Q c` for a nonzero
scalar `s`. Then `(a, c) ↦ φ a + S c` is a bijection from `A × C` to `B`. -/
theorem blowup_square_chase {K A Z B D C : Type*} [Field K]
    [AddCommGroup A] [AddCommGroup Z] [AddCommGroup B] [AddCommGroup D]
    [Module K Z] [Module K D]
    (φ : A →+ B) (ι : A →+ Z) (j : B →+ D) (π : Z →ₗ[K] D)
    (S : C → B) (Q : C → D) (s : K) (hs : s ≠ 0)
    (hφ : Function.Injective φ)
    (hsquare : ∀ a, j (φ a) = π (ι a))
    (hlift : ∀ y γ, j y = π γ → ∃ a, φ a = y)
    (hΨ : Function.Bijective (fun p : Z × C => π p.1 + Q p.2))
    (hS : ∀ c, j (S c) = s • Q c) :
    Function.Bijective (fun p : A × C => φ p.1 + S p.2) := by
  constructor
  · rintro ⟨a, c⟩ ⟨a', c'⟩ h
    simp only at h
    have hj := congrArg j h
    simp only [map_add, hsquare, hS] at hj
    have hscaled : π (s⁻¹ • ι a) + Q c = π (s⁻¹ • ι a') + Q c' := by
      have := congrArg (fun x => s⁻¹ • x) hj
      simpa [smul_add, smul_smul, inv_mul_cancel₀ hs, map_smul] using this
    have hp := hΨ.1 (a₁ := (s⁻¹ • ι a, c)) (a₂ := (s⁻¹ • ι a', c')) hscaled
    have hc : c = c' := congrArg Prod.snd hp
    subst hc
    have ha : a = a' := hφ (add_right_cancel h)
    rw [ha]
  · intro x
    obtain ⟨⟨γ, c⟩, hγ⟩ := hΨ.2 (s⁻¹ • j x)
    simp only at hγ
    have hjx : j x = π (s • γ) + s • Q c := by
      have := congrArg (fun v => s • v) hγ
      simpa [smul_add, smul_smul, mul_inv_cancel₀ hs, map_smul, eq_comm] using this
    obtain ⟨a, ha⟩ := hlift (x - S c) (s • γ) (by
      rw [map_sub, hS, hjx]
      exact add_sub_cancel_right _ _)
    exact ⟨(a, c), by simp [ha]⟩

end HodgeAtoms
