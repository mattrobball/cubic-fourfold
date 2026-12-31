module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- A filtered admissible substitution whose reduced coefficients with the unit index in the
second slot are the pairing at the trivial curve class and vanish elsewhere has the unit basis
vector as a right unit for its evaluated product. -/
theorem star_right_unit {A V L M_Y : Type*}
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
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (hpair : ∀ l, pair l 1 = 0) (hcY : c_Y 1 = 1)
    (hne : ∀ (i k : L) (d : M_Y) (I : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ),
      (d, I) ≠ (1, 0) → a i l₀ k d I = 0)
    (hone : ∀ i k : L, a i l₀ k 1 0 = B (φ i) (φ k))
    (w : A ⊗[ℂ] V) : star w (1 ⊗ₜ[ℂ] φ l₀) = w := by
  have hbasis := basis_mem hfil
  have htmul := star_tmul hfil
  unfold filteredActualQuantumCoefficientSubstitution at hfil
  obtain ⟨_, _, hsep, _, hdeg0, _, _, _, hBnondeg, _, hBdual, _, _, _, _, _, _, hexplimit, _, _,
    hcsum, _, _, hstarbasis, _⟩ := hfil
  dsimp only at hcsum hexplimit
  have hexp1 : exp_v 1 = 1 := by
    have hmem : ∀ m : ℕ, exp_v 1 - 1 ∈ F m := by
      intro m
      obtain ⟨N, hN⟩ := hexplimit 1 m
      have hsum : ∀ n : ℕ, 0 < n →
          (∑ r ∈ Finset.range n,
            (((Nat.factorial r : ℂ)⁻¹) •
              (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, (pair l 1) • v l) ^ r)) = 1 := by
        intro n hn
        have hinner : (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, (pair l 1) • v l) = 0 := by
          simp [hpair]
        rw [hinner, Finset.sum_eq_single 0]
        · simp
        · intro r _ hr0
          simp [zero_pow hr0]
        · intro h0not
          exact (h0not (Finset.mem_range.mpr hn)).elim
      have h := hN (max N 1) (le_max_left _ _)
      rw [hsum _ (by omega)] at h
      exact h
    exact sub_eq_zero.mp (hsep _ hmem)
  have hmono0 : (((Finset.univ : Finset {l : L // l ≠ l₀ ∧ deg l ≠ 2}).sort (· ≤ ·)).map
      (fun l => u' l ^ ((0 : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) l))).prod = 1 := by
    simp
  have hunit : ∀ i k : L, c_eval i l₀ k = algebraMap ℂ A (B (φ i) (φ k)) := by
    intro i k
    have hexp0 : Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l 1 * h l) = 1 := by
      simp [hpair]
    have hterm0 : (a i l₀ k 1 0 * Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2},
          pair l 1 * h l)) • (c_Y 1 * exp_v 1 *
          (((Finset.univ : Finset {l : L // l ≠ l₀ ∧ deg l ≠ 2}).sort (· ≤ ·)).map
            (fun l => u' l ^ ((0 : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) l))).prod) =
        algebraMap ℂ A (B (φ i) (φ k)) := by
      rw [hone, hexp0, hcY, hexp1, hmono0]
      simp [Algebra.smul_def]
    have hsum := hcsum i l₀ k
    have hmem : ∀ m : ℕ, c_eval i l₀ k - algebraMap ℂ A (B (φ i) (φ k)) ∈ F m := by
      intro m
      have h1 := hsum m {((1 : M_Y), (0 : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ))} (by
        intro p hp
        by_cases hp0 : p = ((1 : M_Y), (0 : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ))
        · simp [hp0]
        · have hp1 : (p.1, p.2) ≠ (1, 0) := hp0
          rw [hne i k p.1 p.2 hp1, zero_mul, zero_smul] at hp
          exact absurd (Ideal.zero_mem _) hp)
      rw [Finset.sum_singleton, hterm0] at h1
      exact h1
    exact sub_eq_zero.mp (hsep _ hmem)
  have hexpand : ∀ i : L, φ i = ∑ k : L, B (φ i) (φ k) • d_dual k := by
    intro i
    have hB : ∀ l : L, B (φ i - ∑ k : L, B (φ i) (φ k) • d_dual k) (φ l) = 0 := by
      intro l
      rw [map_sub, LinearMap.sub_apply]
      have hsum : B (∑ k : L, B (φ i) (φ k) • d_dual k) (φ l) = B (φ i) (φ l) := by
        rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single l]
        · simp [hBdual]
        · intro k _ hkl
          simp [hBdual, Ne.symm hkl]
        · intro hlnot
          simp at hlnot
      rw [hsum, sub_self]
    have hz : φ i - ∑ k : L, B (φ i) (φ k) • d_dual k = 0 := by
      apply hBnondeg.1
      intro y
      have : B (φ i - ∑ k : L, B (φ i) (φ k) • d_dual k) = 0 := φ.ext fun l => hB l
      rw [this, LinearMap.zero_apply]
    exact sub_eq_zero.mp hz
  have hstar1 : ∀ (x : A) (i : L) (p : ZMod 2), x ∈ 𝒜 p →
      star (x ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ l₀) = x ⊗ₜ[ℂ] φ i := by
    intro x i p hx
    have hφ0 : φ l₀ ∈ 𝒱 (0 : ZMod 2) := by
      have h0 := hbasis l₀
      rwa [hdeg0, Int.cast_zero] at h0
    have h1mem : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
    rw [htmul p 0 _ _ x 1 _ _ hx h1mem (hbasis i) hφ0]
    simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul, mul_one]
    rw [hstarbasis i l₀]
    conv_rhs => rw [hexpand i]
    rw [Finset.smul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hunit i k, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, ← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul]
  have hxdecomp : ∀ x : A, x =
      ((DirectSum.decompose 𝒜 x) 0 : A) + ((DirectSum.decompose 𝒜 x) 1 : A) := by
    intro x
    classical
    have h1 : x = ∑ p : ZMod 2, ((DirectSum.decompose 𝒜 x) p : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have : (DirectSum.decompose 𝒜 x) p = 0 := DFinsupp.notMem_support_iff.mp hp
      rw [this]
      rfl
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rwa [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h1
  have hbasisall : ∀ (x : A) (i : L), star (x ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ l₀) = x ⊗ₜ[ℂ] φ i := by
    intro x i
    rw [hxdecomp x, TensorProduct.add_tmul, map_add, AddMonoidHom.add_apply,
      hstar1 _ i 0 (DirectSum.decompose 𝒜 x 0).2, hstar1 _ i 1 (DirectSum.decompose 𝒜 x 1).2]
  induction w using TensorProduct.inductionOn with
  | tmul x α =>
    have hα : x ⊗ₜ[ℂ] α = ∑ i : L, (φ.repr α i • x) ⊗ₜ[ℂ] φ i := by
      conv_lhs => rw [← φ.sum_repr α]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [hα, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => hbasisall _ i
  | add v1 v2 h1 h2 =>
    rw [map_add, AddMonoidHom.add_apply, h1, h2]

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
