module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- Left multiplication by an even-total pure tensor `a ⊗ φ i`, where `a` has the
parity of `φ i`, is coefficient-linear in its second argument for the evaluated
product of a filtered admissible substitution. -/
theorem star_smul_right_of_even_total {A V L M_Y : Type*}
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
    (i : L) {a : A} (ha : a ∈ 𝒜 ((deg i : ZMod 2))) (c : A) (y : A ⊗[ℂ] V) :
    star (a ⊗ₜ[ℂ] φ i) (c • y) = c • star (a ⊗ₜ[ℂ] φ i) y := by
  have hsign : ∀ r p q : ZMod 2, (-1 : A) ^ (r.val * (p + q).val) =
      (-1 : A) ^ (r.val * q.val) * (-1 : A) ^ (r.val * p.val) := by
    have hv : ∀ k : ZMod 2, k.val = 0 ∨ k.val = 1 := by
      intro k
      have hlt : k.val < 2 := ZMod.val_lt k
      omega
    intro r p q
    rw [ZMod.val_add]
    rcases hv r with hr | hr <;> rcases hv p with hp | hp <;> rcases hv q with hq | hq <;>
      rw [hr, hp, hq] <;> norm_num
  have hmulmem : ∀ {p q : ZMod 2} {x y : A}, x ∈ 𝒜 p → y ∈ 𝒜 q → x * y ∈ 𝒜 (p + q) := by
    intro p q x y hx hy
    exact SetLike.GradedMul.mul_mem hx hy
  have hpure : ∀ (p q : ZMod 2) (c' b : A) (j : L), c' ∈ 𝒜 p → b ∈ 𝒜 q →
      star (a ⊗ₜ[ℂ] φ i) (c' • (b ⊗ₜ[ℂ] φ j)) =
        c' • star (a ⊗ₜ[ℂ] φ i) (b ⊗ₜ[ℂ] φ j) := by
    intro p q c' b j hc' hb
    have hφi : φ i ∈ 𝒱 ((deg i : ZMod 2)) := basis_mem hfil i
    have hφj : φ j ∈ 𝒱 ((deg j : ZMod 2)) := basis_mem hfil j
    have hcb : c' * b ∈ 𝒜 (p + q) := hmulmem hc' hb
    have hca : c' * a = (-1 : A) ^ (p.val * (deg i : ZMod 2).val) * (a * c') :=
      supercommute hfil p ((deg i : ZMod 2)) c' a hc' ha
    have hsign' : (-1 : A) ^ ((deg i : ZMod 2).val * (p + q).val) =
        (-1 : A) ^ ((deg i : ZMod 2).val * q.val) *
          (-1 : A) ^ (p.val * (deg i : ZMod 2).val) := by
      rw [mul_comm p.val ((deg i : ZMod 2).val)]
      exact hsign ((deg i : ZMod 2)) p q
    have hcoeff : (-1 : A) ^ ((deg i : ZMod 2).val * (p + q).val) * (a * (c' * b)) =
        c' * ((-1 : A) ^ ((deg i : ZMod 2).val * q.val) * (a * b)) := by
      calc (-1 : A) ^ ((deg i : ZMod 2).val * (p + q).val) * (a * (c' * b))
        _ = ((-1 : A) ^ ((deg i : ZMod 2).val * q.val) *
            (-1 : A) ^ (p.val * (deg i : ZMod 2).val)) * (a * (c' * b)) := by
          rw [hsign']
        _ = (-1 : A) ^ ((deg i : ZMod 2).val * q.val) *
            (((-1 : A) ^ (p.val * (deg i : ZMod 2).val) * (a * c')) * b) := by
            simp only [mul_assoc]
        _ = (-1 : A) ^ ((deg i : ZMod 2).val * q.val) * ((c' * a) * b) := by
            rw [← hca]
        _ = (-1 : A) ^ ((deg i : ZMod 2).val * q.val) * (c' * (a * b)) := by
            rw [mul_assoc]
        _ = c' * ((-1 : A) ^ ((deg i : ZMod 2).val * q.val) * (a * b)) := by
            rw [← mul_assoc ((-1 : A) ^ ((deg i : ZMod 2).val * q.val)) c' (a * b),
              ((Commute.neg_one_left c').pow_left _).eq,
              mul_assoc c' ((-1 : A) ^ ((deg i : ZMod 2).val * q.val)) (a * b)]
    calc star (a ⊗ₜ[ℂ] φ i) (c' • (b ⊗ₜ[ℂ] φ j))
        _ = star (a ⊗ₜ[ℂ] φ i) ((c' * b) ⊗ₜ[ℂ] φ j) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul]
        _ = ((-1 : A) ^ ((deg i : ZMod 2).val * (p + q).val) * (a * (c' * b))) •
            star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j) :=
          star_tmul hfil _ _ _ _ _ _ _ _ ha hcb hφi hφj
        _ = c' • (((-1 : A) ^ ((deg i : ZMod 2).val * q.val) * (a * b)) •
            star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j)) := by
          rw [hcoeff, smul_smul]
        _ = c' • star (a ⊗ₜ[ℂ] φ i) (b ⊗ₜ[ℂ] φ j) := by
          rw [star_tmul hfil _ _ _ _ _ _ _ _ ha hb hφi hφj]
  have htmul_homog : ∀ (p : ZMod 2) (c' : A), c' ∈ 𝒜 p → ∀ (b : A) (j : L),
      star (a ⊗ₜ[ℂ] φ i) (c' • (b ⊗ₜ[ℂ] φ j)) =
        c' • star (a ⊗ₜ[ℂ] φ i) (b ⊗ₜ[ℂ] φ j) := by
    intro p c' hc' b j
    induction b using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
    | zero => simp
    | homogeneous m => exact hpure p _ c' (m : A) j hc' m.2
    | add x y hx hy => simp only [TensorProduct.add_tmul, smul_add, map_add, hx, hy]
  have htmul : ∀ (c' b : A) (j : L),
      star (a ⊗ₜ[ℂ] φ i) (c' • (b ⊗ₜ[ℂ] φ j)) =
        c' • star (a ⊗ₜ[ℂ] φ i) (b ⊗ₜ[ℂ] φ j) := by
    intro c' b j
    induction c' using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
    | zero => simp
    | homogeneous m => exact htmul_homog _ (m : A) m.2 b j
    | add x y hx hy => simp only [add_smul, map_add, hx, hy]
  set bA := φ.baseChange A with hbA
  have hy : y = ∑ j : L, (bA.repr y j) • bA j := (bA.sum_repr y).symm
  rw [hy]
  simp only [Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hbj : (bA.repr y j) • bA j = (bA.repr y j) ⊗ₜ[ℂ] φ j := by
    simp [hbA, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul]
  rw [hbj]
  exact htmul c (bA.repr y j) j

end HodgeAtoms
