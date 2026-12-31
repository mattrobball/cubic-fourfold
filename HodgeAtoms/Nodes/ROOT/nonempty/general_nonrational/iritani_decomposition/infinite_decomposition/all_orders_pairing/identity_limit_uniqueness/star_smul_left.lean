module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- The evaluated product of a filtered admissible substitution is linear over the coefficient
algebra in its first argument. -/
theorem star_smul_left {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : LinearMap.BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a𝒸 : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a𝒸 u h v u' exp_v c_eval star)
    (c : A) (x y : A ⊗[ℂ] V) : star (c • x) y = c • star x y := by
  -- homogeneous coefficients and homogeneous classes
  have h1 : ∀ (p q s i j : ZMod 2) (c' a b : A) (v w : V), c' ∈ 𝒜 p → a ∈ 𝒜 q → b ∈ 𝒜 s →
      v ∈ 𝒱 i → w ∈ 𝒱 j →
      star ((c' * a) ⊗ₜ[ℂ] v) (b ⊗ₜ[ℂ] w) = c' • star (a ⊗ₜ[ℂ] v) (b ⊗ₜ[ℂ] w) := by
    intro p q s i j c' a b v w hc ha hb hv hw
    rw [star_tmul hfil _ _ _ _ _ _ _ _ (SetLike.GradedMul.mul_mem hc ha) hb hv hw,
      star_tmul hfil _ _ _ _ _ _ _ _ ha hb hv hw, smul_smul]
    refine congrArg (· • star ((1 : A) ⊗ₜ[ℂ] v) ((1 : A) ⊗ₜ[ℂ] w)) ?_
    rw [← mul_assoc c', ← ((Commute.neg_one_left c').pow_left _).eq, mul_assoc, mul_assoc]
  have h2 : ∀ (c' a b : A) (v w : V),
      star ((c' * a) ⊗ₜ[ℂ] v) (b ⊗ₜ[ℂ] w) = c' • star (a ⊗ₜ[ℂ] v) (b ⊗ₜ[ℂ] w) := by
    intro c' a b v w
    induction c' using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul, TensorProduct.add_tmul, map_add, AddMonoidHom.add_apply, hx, hy, add_smul]
    | homogeneous mc =>
      induction a using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
      | zero => simp
      | add x y hx hy =>
        rw [mul_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add,
          AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hy, smul_add]
      | homogeneous ma =>
        induction b using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
        | zero => simp
        | add x y hx hy =>
          rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, smul_add]
        | homogeneous mb =>
          induction v using DirectSum.Decomposition.inductionOn (ℳ := 𝒱) with
          | zero => simp
          | add x y hx hy =>
            rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add,
              AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hy, smul_add]
          | homogeneous mv =>
            induction w using DirectSum.Decomposition.inductionOn (ℳ := 𝒱) with
            | zero => simp
            | add x y hx hy =>
              rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, smul_add]
            | homogeneous mw => exact h1 _ _ _ _ _ _ _ _ _ _ mc.2 ma.2 mb.2 mv.2 mw.2
  induction x with
  | add x x' hx hx' =>
    rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hx',
      smul_add]
  | tmul a v =>
    induction y with
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', smul_add]
    | tmul b w => rw [TensorProduct.smul_tmul', smul_eq_mul, h2]

end HodgeAtoms
