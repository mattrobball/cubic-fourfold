module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.Defs

public section

open scoped DirectSum
namespace HodgeAtoms

/-- A matrix supported in equal degrees commutes with each projection in
a graded basis. Thus both the action and its inverse preserve each degree. -/
theorem homogeneous_action_of_basis_matrix
    {R : Type*} [CommRing R] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {J : Type*} [Fintype J]
    (b : Module.Basis J R (⨁ n, A n)) (d : J → ℕ)
    (hb : ∀ i, ∃ a, b i = DirectSum.of _ (d i) a)
    (g : (⨁ n, A n) ≃ₗ[R] (⨁ n, A n))
    (W : Matrix J J R) (hW : ∀ i j, W i j ≠ 0 → d i = d j)
    (hg : ∀ j, g (b j) = ∑ i, W i j • b i) (n : ℕ) (x : ⨁ m, A m)
    (hx : ∃ a, x = DirectSum.of _ n a) :
    (∃ a, g.symm x = DirectSum.of _ n a) ∧ (∃ a, g x = DirectSum.of _ n a) := by
  let π := DirectSum.lof R ℕ A n ∘ₗ DirectSum.component R ℕ A n
  have ho (m : ℕ) (a : A m) :
      π (DirectSum.of _ m a) = if m = n then DirectSum.of _ m a else 0 := by
    by_cases h : m = n
    · subst m
      simp only [π, LinearMap.comp_apply, ite_true, ← DirectSum.lof_eq_of R,
        DirectSum.component.lof_self]
    · simp [π, h, ← DirectSum.lof_eq_of R, DirectSum.component.of]
  have hp (j : J) : π (b j) = if d j = n then b j else 0 := by
    obtain ⟨a, ha⟩ := hb j
    rw [ha, ho]
  have hcomm : π.comp g.toLinearMap = g.toLinearMap.comp π := by
    refine b.ext fun j => ?_
    change π (g (b j)) = g (π (b j))
    rw [hp, hg, map_sum]
    by_cases h : d j = n
    · rw [ite_eq_left h, hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : W i j = 0
      · simp [h0]
      rw [map_smul, hp, ite_eq_left ((hW i j h0).trans h)]
    · rw [ite_eq_right h, map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h0 : W i j = 0
      · simp [h0]
      rw [map_smul, hp, ite_eq_right (fun hi => h ((hW i j h0).symm.trans hi)), smul_zero]
  have hpfix : π x = x := by
    obtain ⟨a, rfl⟩ := hx
    rw [ho, ite_eq_left rfl]
  have commute (v) : π (g v) = g (π v) := LinearMap.congr_fun hcomm v
  refine ⟨⟨DirectSum.component R ℕ A n (g.symm x), ?_⟩,
    ⟨DirectSum.component R ℕ A n (g x), ?_⟩⟩
  · change g.symm x = π (g.symm x)
    apply g.injective
    rw [← commute, g.apply_symm_apply, hpfix]
  · change g x = π (g x)
    rw [commute, hpfix]

end HodgeAtoms
