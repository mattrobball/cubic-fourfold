module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.product_transport
import Mathlib.RingTheory.Ideal.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution


/-- A scalar modulo elements whose powers tend to zero is unique, even for a
filtration by left ideals of a noncommutative algebra. -/
theorem scalar_unique_of_pow_mem {T : Type*} [Ring T] [Algebra ℂ T] [Nontrivial T]
    (G : ℕ → Ideal T) (sep : ∀ x, (∀ m, x ∈ G m) → x = 0)
    {x y : T} {c d : ℂ}
    (he : algebraMap ℂ T c + x = algebraMap ℂ T d + y)
    (hx : ∀ m, ∃ n : ℕ, x ^ n ∈ G m) (hy : ∀ m, ∃ n : ℕ, y ^ n ∈ G m) :
    c = d := by
  have hdiff : y + -x = algebraMap ℂ T (c - d) := by
    rw [map_sub]
    calc
      _ = (algebraMap ℂ T d + y) - x - algebraMap ℂ T d := by abel
      _ = _ := by rw [← he, add_sub_cancel_right]
  have hcomm : Commute y (-x) := by
    have h : Commute y (y + -x) := by
      rw [hdiff]
      exact (Algebra.commutes _ _).symm
    simpa only [add_sub_cancel_left] using h.sub_right (Commute.refl y)
  by_contra h
  apply one_ne_zero (α := T)
  apply sep
  intro m
  obtain ⟨i, hi⟩ := hx m
  obtain ⟨j, hj⟩ := hy m
  have hn : (-x) ^ i ∈ G m := by
    rw [neg_pow]
    exact (G m).mul_mem_left _ hi
  have hp := (G m).add_pow_add_pred_mem_of_pow_mem_of_commute hj hn hcomm
  rw [hdiff, ← map_pow] at hp
  have hm := (G m).mul_mem_left (algebraMap ℂ T (((c-d) ^ (j+i-1))⁻¹)) hp
  rwa [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr h)), map_one] at hm

/-- A homogeneous basis determines the pieces of a direct sum decomposition. -/
theorem pieces_eq_of_basis {V L P : Type*} [AddCommGroup V] [Module ℂ V]
    [DecidableEq P] (φ : Module.Basis L ℂ V) (p : L → P)
    (U W : P → Submodule ℂ V) [DirectSum.Decomposition U] [DirectSum.Decomposition W]
    (hu : ∀ i, φ i ∈ U (p i)) (hw : ∀ i, φ i ∈ W (p i)) : U = W := by
  funext q
  let proj (D : P → Submodule ℂ V) [DirectSum.Decomposition D] : V →ₗ[ℂ] V :=
    (D q).subtype ∘ₗ (DirectSum.component ℂ P (fun i => ↥(D i)) q) ∘ₗ
      (DirectSum.decomposeLinearEquiv D).toLinearMap
  have he : proj U = proj W := by
    apply φ.ext
    intro i
    change (DirectSum.decompose U (φ i) q : V) = (DirectSum.decompose W (φ i) q : V)
    by_cases h : p i = q
    · subst q
      exact (DirectSum.decompose_of_mem_same U (hu i)).trans
        (DirectSum.decompose_of_mem_same W (hw i)).symm
    exact (DirectSum.decompose_of_mem_ne U (hu i) h).trans
      (DirectSum.decompose_of_mem_ne W (hw i) h).symm
  apply le_antisymm
  · intro x hx
    have hh : proj W x = x := (LinearMap.congr_fun he.symm x).trans
      (DirectSum.decompose_of_mem_same U hx)
    exact hh ▸ (show proj W x ∈ W q from (DirectSum.decompose W x q).property)
  · intro x hx
    have hh : proj U x = x := (LinearMap.congr_fun he x).trans
      (DirectSum.decompose_of_mem_same W hx)
    exact hh ▸ (show proj U x ∈ U q from (DirectSum.decompose U x q).property)

/-- Transport evaluated products with independent witnesses of parity and of the
divisor splitting, by checking the nonunit coordinates and curve images. -/
theorem star_map_of_coordinates {A T V L M_Y : Type*}
    [Ring T] [Algebra ℂ T] [Nontrivial T]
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
    [dv : DirectSum.Decomposition 𝒱]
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

    {𝒲 : ZMod 2 → Submodule ℂ V} [dw : DirectSum.Decomposition 𝒲]
    {hT : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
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
      grT 𝒯 𝒲 G φ l₀ deg B d_dual BT pair cT a t hT w t' exp_w evalT starT)
    (σ : A →ₐ[ℂ] T) (hσ : ∀ m, ∃ n, ∀ x ∈ F n, σ x ∈ G m)
    (hc : ∀ c, σ (c_Y c) = cT c) (hu : ∀ i, i ≠ l₀ → σ (u i) = t i)
    (hp : ∀ p x, x ∈ 𝒜 p → σ x ∈ 𝒯 p)
    (x y : A ⊗[ℂ] V) :
    σ.toLinearMap.rTensor V (star x y) =
      starT (σ.toLinearMap.rTensor V x) (σ.toLinearMap.rTensor V y) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, hφ, _, _, _, _, _, hv, _, hvpow, _⟩ := unfolding hfil
  obtain ⟨_, _, hsep, _, _, _, _, hψ, _, _, _, _, _, hw, _, hwpow, _⟩ := unfolding htgt
  have hpieces := pieces_eq_of_basis φ (fun i => (deg i : ZMod 2)) 𝒱 𝒲 hφ hψ
  subst 𝒲
  have hd : dw = dv := Subsingleton.elim _ _
  subst dw
  have hh : h = hT := by
    funext l
    have he := hu l.1 l.2.1
    rw [(hv l).1, (hw l).1, map_add, AlgHom.commutes] at he
    apply scalar_unique_of_pow_mem G hsep he
    · intro m
      obtain ⟨n, hn⟩ := hσ m
      obtain ⟨k, hk⟩ := hvpow l n
      exact ⟨k, by rw [← map_pow]; exact hn _ (hk k le_rfl)⟩
    · intro m
      obtain ⟨k, hk⟩ := hwpow l m
      exact ⟨k, hk k le_rfl⟩
  subst hT
  exact star_map_between hfil htgt σ hσ hc hu hp x y

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
