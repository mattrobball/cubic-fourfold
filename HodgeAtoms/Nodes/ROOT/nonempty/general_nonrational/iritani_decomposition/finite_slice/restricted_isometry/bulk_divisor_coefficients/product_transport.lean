module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.even_product_self_adjoint.api
import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- Continuous change of filtered coefficient algebras for the evaluated quantum product.
The divisor constants agree, and the unit coordinate need not be preserved. -/
theorem star_map_between {A T V L M_Y : Type*}
    [Ring T] [Algebra ℂ T]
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

    {grT : ℤ × ZMod 2 → Submodule ℂ T}
    [GradedRing grT] [SupercommutativeAlgebra T grT]
    {𝒯 : ZMod 2 → Submodule ℂ T} [GradedAlgebra 𝒯]
    {G : ℕ → Ideal T}
    {BT : (T ⊗[ℂ] V) →+ (T ⊗[ℂ] V) →+ T}
    {cT : M_Y → T} {t : L → T}
    {w : {l : L // l ≠ l₀ ∧ deg l = 2} → T}
    {t' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → T}
    {exp_w : M_Y → T}
    {evalT : L → L → L → T}
    {starT : (T ⊗[ℂ] V) →+ (T ⊗[ℂ] V) →+ (T ⊗[ℂ] V)}
    (htgt : filteredActualQuantumCoefficientSubstitution
      grT 𝒯 𝒱 G φ l₀ deg B d_dual BT pair cT a t h w t' exp_w evalT starT)
    (σ : A →ₐ[ℂ] T) (hσ : ∀ m, ∃ n, ∀ x ∈ F n, σ x ∈ G m)
    (hc : ∀ c, σ (c_Y c) = cT c) (hu : ∀ i, i ≠ l₀ → σ (u i) = t i)
    (hp : ∀ p x, x ∈ 𝒜 p → σ x ∈ 𝒯 p)
    (x y : A ⊗[ℂ] V) :
    σ.toLinearMap.rTensor V (star x y) =
      starT (σ.toLinearMap.rTensor V x) (σ.toLinearMap.rTensor V y) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, hφ, _, _, _, _, _, hv, hu', _, _, hexp, _, hfin, happ,
    hstar, _, hsum, _⟩ := HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.unfolding hfil
  obtain ⟨_, _, hsep, _, _, _, _, _, _, _, _, _, _, hw, ht', _, _, hexpT, _, hfinT, happT,
    hstarT, _, hsumT, _⟩ := HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.unfolding htgt
  have hvw : ∀ l, σ (v l) = w l := by
    intro l
    have he := hu l.1 l.2.1
    rw [(hv l).1, (hw l).1, map_add, AlgHom.commutes] at he
    exact add_left_cancel he
  have hut : ∀ l, σ (u' l) = t' l := by
    intro l
    rw [← (hu' l).1, ← (ht' l).1, hu _ l.2.1]
  have hExp : ∀ c, σ (exp_v c) = exp_w c := by
    intro c
    refine sub_eq_zero.mp (hsep _ fun m => ?_)
    obtain ⟨n,hn⟩ := hσ m
    obtain ⟨i,hi⟩ := hexp c n
    obtain ⟨j,hj⟩ := hexpT c m
    have h₁ := hn _ (hi (max i j) (le_max_left _ _))
    have h₂ := hj (max i j) (le_max_right _ _)
    simp only [map_sub, map_sum, map_smul, map_pow, hvw] at h₁
    simpa only [sub_sub_sub_cancel_right] using sub_mem h₁ h₂
  have hEval : ∀ i j k, σ (c_eval i j k) = evalT i j k := by
    intro i j k
    refine sub_eq_zero.mp (hsep _ fun m => ?_)
    obtain ⟨n,hn⟩ := hσ m
    let S := (hfin i j k n).toFinset ∪ (hfinT i j k m).toFinset
    have h₁ := hn _ (happ i j k n S fun p h =>
      Finset.mem_union_left _ ((hfin i j k n).mem_toFinset.mpr h))
    have h₂ := happT i j k m S fun p h =>
      Finset.mem_union_right _ ((hfinT i j k m).mem_toFinset.mpr h)
    simp only [map_sub, map_sum, map_smul, map_mul, map_list_prod, List.map_map,
      Function.comp_def, map_pow, hc, hExp, hut] at h₁
    simpa only [sub_sub_sub_cancel_right] using sub_mem h₁ h₂
  have hprod : ∀ (i j : L) (p q : ZMod 2) (x y : A), x ∈ 𝒜 p → y ∈ 𝒜 q →
      star (x ⊗ₜ[ℂ] φ i) (y ⊗ₜ[ℂ] φ j) =
        ∑ l, ((-1 : A) ^ ((deg i : ZMod 2).val * q.val) * (x * y) * c_eval i j l) ⊗ₜ[ℂ]
          d_dual l := by
    intro i j p q x y hx hy
    rw [hstar _ _ _ _ x y (φ i) (φ j) hx hy (hφ i) (hφ j), hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hprodT : ∀ (i j : L) (p q : ZMod 2) (x y : T), x ∈ 𝒯 p → y ∈ 𝒯 q →
      starT (x ⊗ₜ[ℂ] φ i) (y ⊗ₜ[ℂ] φ j) =
        ∑ l, ((-1 : T) ^ ((deg i : ZMod 2).val * q.val) * (x * y) * evalT i j l) ⊗ₜ[ℂ]
          d_dual l := by
    intro i j p q x y hx hy
    rw [hstarT _ _ _ _ x y (φ i) (φ j) hx hy (hφ i) (hφ j), hsumT, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have key : ∀ (i j : L) (p q : ZMod 2) (x y : A), x ∈ 𝒜 p → y ∈ 𝒜 q →
      σ.toLinearMap.rTensor V (star (x ⊗ₜ[ℂ] φ i) (y ⊗ₜ[ℂ] φ j)) =
        starT (σ x ⊗ₜ[ℂ] φ i) (σ y ⊗ₜ[ℂ] φ j) := by
    intro i j p q x y hx hy
    rw [hprod i j p q x y hx hy, hprodT i j p q _ _ (hp p x hx) (hp q y hy), map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    simp only [map_mul, map_pow, map_neg, map_one, hEval]
  let Θ : (A ⊗[ℂ] V) →+ (T ⊗[ℂ] V) := (σ.toLinearMap.rTensor V).toAddMonoidHom
  have h1 : ∀ (q : ZMod 2) (y : A) (j : L), y ∈ 𝒜 q → ∀ x : A ⊗[ℂ] V,
      Θ (star x (y ⊗ₜ[ℂ] φ j)) = starT (Θ x) (Θ (y ⊗ₜ[ℂ] φ j)) :=
    fun q y j hy x => DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ
      (Θ.comp (star.flip (y ⊗ₜ[ℂ] φ j))) ((starT.flip (Θ (y ⊗ₜ[ℂ] φ j))).comp Θ)
      fun p x i hx => key i j p q x y hx hy) x
  exact DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ (Θ.comp (star x))
    ((starT (Θ x)).comp Θ) fun q y j hy => h1 q y j hy x) y

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
