module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

namespace HodgeAtoms

/-- Let `e : U ≃ Y'` and `t : Y' ≃ X` be complex-linear equivalences, let a family `a g` of
automorphisms of `U` contain the automorphisms `ρ z` for `z` on the circle, and let `C` be a
linear endomorphism of `X` commuting with every `a g` transported to `X`. If `A` is the image in
`Y'` of the common fixed space of the `a g`, and for every integer `w` the `z ^ w`-eigenspace of
the transported `ρ` in `Y'` is the sum of the `piece p q` with `p - q = w`, then `C` preserves
the image of `A` in `X` and sends the image of each `piece p q` into the sum of the images of the
pieces of the same weight `p - q`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.commuting_preservation"]
theorem commuting_preserves_fixed_and_weights
    {U Y' X Γ : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y'] [Module ℂ Y']
    [AddCommGroup X] [Module ℂ X]
    (e : U ≃ₗ[ℂ] Y') (t : Y' ≃ₗ[ℂ] X) (a : Γ → U ≃ₗ[ℂ] U)
    (ρ : Circle → U ≃ₗ[ℂ] U) (c : Circle → Γ) (hρ : ∀ z v, a (c z) v = ρ z v)
    (A : Submodule ℂ Y')
    (hA : ∀ y, y ∈ A ↔ ∀ g, e (a g (e.symm y)) = y)
    (piece : ℕ → ℕ → Submodule ℂ Y')
    (hwt : ∀ w : ℤ, {x : Y' | ∀ z : Circle, e (ρ z (e.symm x)) = (z : ℂ) ^ w • x} =
      ↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = w then piece p q else ⊥))
    (C : X → X) (hC : IsLinearMap ℂ C)
    (hcomm : ∀ g x, t (e (a g (e.symm (t.symm (C x))))) =
      C (t (e (a g (e.symm (t.symm x)))))) :
    (∀ x ∈ A.map t.toLinearMap, C x ∈ A.map t.toLinearMap) ∧
    ∀ p q, ∀ x ∈ (piece p q).map t.toLinearMap,
      C x ∈ ⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then (piece p' q').map t.toLinearMap else ⊥ := by
  have hcomm' : ∀ g (y : Y'), e (a g (e.symm (t.symm (C (t y))))) =
      t.symm (C (t (e (a g (e.symm y))))) := by
    intro g y
    have h := hcomm g (t y)
    simp only [LinearEquiv.symm_apply_apply] at h
    exact t.injective (by simpa using h)
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨t.symm (C (t y)), (hA _).2 fun g => ?_, by simp⟩
    rw [hcomm' g y, (hA y).1 hy g]
  · rintro p q _ ⟨y, hy, rfl⟩
    have hmem : y ∈ (⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥ : Submodule ℂ Y') := by
      refine Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem q ?_)
      simpa using hy
    have hy' : ∀ z : Circle, e (ρ z (e.symm y)) = (z : ℂ) ^ ((p : ℤ) - q) • y := by
      have : y ∈ {x : Y' | ∀ z : Circle,
          e (ρ z (e.symm x)) = (z : ℂ) ^ ((p : ℤ) - q) • x} := by
        rw [hwt]
        exact hmem
      exact this
    have himage : t.symm (C (t y)) ∈ (⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥ : Submodule ℂ Y') := by
      have : t.symm (C (t y)) ∈ {x : Y' | ∀ z : Circle,
          e (ρ z (e.symm x)) = (z : ℂ) ^ ((p : ℤ) - q) • x} := by
        intro z
        have h := hcomm' (c z) y
        simp only [hρ] at h
        rw [h, hy' z, map_smul, hC.map_smul, map_smul]
      rw [hwt] at this
      exact this
    have hmap : (⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then piece p' q' else ⊥ : Submodule ℂ Y').map
          t.toLinearMap ≤ ⨆ (p' : ℕ) (q' : ℕ),
        if (p' : ℤ) - q' = (p : ℤ) - q then (piece p' q').map t.toLinearMap else ⊥ := by
      simp only [Submodule.map_iSup]
      refine iSup_mono fun p' => iSup_mono fun q' => ?_
      split_ifs <;> simp
    have := hmap ⟨_, himage, rfl⟩
    simpa using this

end HodgeAtoms
