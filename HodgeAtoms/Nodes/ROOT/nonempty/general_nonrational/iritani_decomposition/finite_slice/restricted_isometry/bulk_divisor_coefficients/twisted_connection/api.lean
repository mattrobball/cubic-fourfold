module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.twisted_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.parity_membership

public section

open CategoryTheory
open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
namespace HodgeAtoms
open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- Bundle a connection as an additive map and lift its twisted Leibniz rule
from the coefficients and multiplication term to all sections. -/
theorem twisted_tensor_connection
    {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (z : A) (hz : ∀ c : A, z * c = c * z)
    (D P : A →ₗ[ℂ] A) (hD : ∀ a b, D (a * b) = D a * b + P a * D b)
    (M : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V))
    (hM : ∀ (a : A) x, M (a • x) = P a • M x) :
    let e := TensorProduct.comm ℂ V A
    ∃ T : (V ⊗[ℂ] A) →+ (V ⊗[ℂ] A),
      (∀ x, T x = ((LinearMap.mulLeft ℂ z) ∘ₗ D).lTensor V x + e.symm (M (e x))) ∧
      ∀ a x, e (T (e.symm (a • e x))) = (z * D a) • e x + P a • e (T x) := by
  intro e
  let δ := (LinearMap.mulLeft ℂ z) ∘ₗ D
  have hδ (a : A) (x : A ⊗[ℂ] V) :
      δ.rTensor V (a • x) = (z * D a) • x + P a • δ.rTensor V x := by
    induction x using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [δ, TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, hD, mul_add, TensorProduct.add_tmul]
      rw [← mul_assoc z (D a), ← mul_assoc z (P a), hz (P a), mul_assoc (P a)]
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
      abel
  let T : (V ⊗[ℂ] A) →+ (V ⊗[ℂ] A) :=
    (δ.lTensor V).toAddMonoidHom +
      e.symm.toLinearMap.toAddMonoidHom.comp (M.comp e.toLinearMap.toAddMonoidHom)
  refine ⟨T, fun _ => rfl, fun a x => ?_⟩
  have hT (v : V ⊗[ℂ] A) : e (T v) = δ.rTensor V (e v) + M (e v) := by
    change e (δ.lTensor V v + e.symm (M (e v))) = _
    rw [map_add, e.apply_symm_apply, LinearMap.rTensor_comm]
  rw [hT, e.apply_symm_apply, hT, hδ, hM, smul_add, add_assoc]

/-- The admissible bulk and curve operators are additive connections. The
coefficient twist in a bulk direction is parity exactly for an odd direction. -/
theorem parameterPullbackOperators_twisted_leibniz {V L M_Y : Type}
    (A : AlgCat.{0} ℂ) [TopologicalSpace A]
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
    {B : LinearMap.BilinForm ℂ V}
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

    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a₀ : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (ops : LaurentConeBulkOperators A C d z a₀ Q b)
    (hp : ∀ q x, x ∈ 𝒜 q → ops.parity x = (-1 : ℤ) ^ q.val • x)
    {Ξ : Type} (κ : Ξ → V) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (hκ : ∀ ξ i, φ.repr (κ ξ) i ≠ 0 → (deg i : ZMod 2) = 0) :
    let e := TensorProduct.comm ℂ V A
    let pull := parameterPullbackOperators A d ops (⇑φ) u star κ χ w
    (∀ k, ∃ T : (V ⊗[ℂ] A) →+ (V ⊗[ℂ] A), (∀ x, T x = pull.1 k x) ∧
      ∀ c x, e (T (e.symm (c • e x))) = (z * ops.bulkDerivative k c) • e x +
        (if Odd (d k) then ops.parity c else c) • e (T x)) ∧
    (∀ ξ, ∃ T : (V ⊗[ℂ] A) →+ (V ⊗[ℂ] A), (∀ x, T x = pull.2 ξ x) ∧
      ∀ c x, e (T (e.symm (c • e x))) =
        (z * ops.curveDerivation (χ ξ) (w ξ) c) • e x + c • e (T x)) := by
  intro e pull
  have hu (i : L) := grading_mem_parity hfil _ _ _ (u_mem_grading hfil i)
  have hz : z ∈ 𝒜 0 := mem_of_parity_apply 𝒜 ops.parity.toLinearMap hp 0 z
    (by simp [ops.parity_z])
  have hzcomm (x : A) : z * x = x * z := by
    induction x using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
    | zero => simp
    | homogeneous x => simpa using supercommute hfil 0 _ z x hz x.2
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  let vec := ∑ i, φ i ⊗ₜ[ℂ] u i
  have hvec (D : A →ₗ[ℂ] A) : e (D.lTensor V vec) = ∑ i, D (u i) ⊗ₜ[ℂ] φ i := by
    simp only [e, vec, map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
  constructor
  · intro k
    let P : A →ₗ[ℂ] A := if Odd (d k) then ops.parity.toLinearMap else LinearMap.id
    have hP (x : A) : P x = if Odd (d k) then ops.parity x else x := by
      unfold P
      split <;> rfl
    have hsign : ∀ q x, x ∈ 𝒜 q → P x = (-1 : A) ^ ((d k : ZMod 2).val * q.val) * x := by
      intro q x hx
      rw [hP]
      by_cases hodd : Odd (d k)
      · rw [ite_eq_left hodd, hp q x hx, ZMod.natCast_eq_one_iff_odd.mpr hodd,
          ← Int.cast_smul_eq_zsmul A, show (1 : ZMod 2).val = 1 by decide]
        simp
      · rw [ite_eq_right hodd, ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp hodd)]
        simp
    let D := ops.bulkDerivative k
    have hd : ∀ x y, D (x * y) = D x * y + P x * D y := by
      intro x y
      rw [hP]
      exact ops.bulkDerivative_mul k x y
    have hm : ∀ (x : A) y, star (e (D.lTensor V vec)) (x • y) =
        P x • star (e (D.lTensor V vec)) y := by
      rw [hvec]
      exact star_smul_right_of_total_parity hfil (d k) P hsign (fun i => D (u i))
        (fun i => ops.bulkDerivative_mem 𝒜 hp k _ _ (hu i))
    obtain ⟨T, hT, hleib⟩ := twisted_tensor_connection z hzcomm D P hd _ hm
    refine ⟨T, ?_, fun c x => ?_⟩
    · intro x
      rw [hT]
      dsimp only [pull, parameterPullbackOperators, e, vec, D]
    · rw [← hP]
      exact hleib c x
  · intro ξ
    let D := ops.curveDerivation (χ ξ) (w ξ)
    let left := κ ξ ⊗ₜ[ℂ] (1 : A) + D.lTensor V vec
    let r (i : L) := algebraMap ℂ A (φ.repr (κ ξ) i) + D (u i)
    have hr : ∀ i, r i ∈ 𝒜 ((deg i : ZMod 2) + 0) := by
      intro i
      rw [add_zero]
      apply (𝒜 _).add_mem _ (ops.curveDerivation_mem 𝒜 hp _ _ _ _ (hu i))
      by_cases h : φ.repr (κ ξ) i = 0
      · rw [h, map_zero]
        exact zero_mem _
      rw [hκ ξ i h, Algebra.algebraMap_eq_smul_one]
      exact (𝒜 0).smul_mem _ (SetLike.one_mem_graded 𝒜)
    have hleft : e left = ∑ i, r i ⊗ₜ[ℂ] φ i := by
      dsimp only [left, r]
      rw [map_add, hvec]
      simp only [TensorProduct.add_tmul, Finset.sum_add_distrib]
      congr 1
      rw [TensorProduct.comm_tmul]
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum, φ.sum_repr]
    have hm : ∀ (x : A) y, star (e left) (x • y) = LinearMap.id (R := ℂ) x • star (e left) y := by
      rw [hleft]
      exact star_smul_right_of_total_parity hfil 0 LinearMap.id (by intros; simp) r hr
    obtain ⟨T, hT, hleib⟩ := twisted_tensor_connection z hzcomm D LinearMap.id
      (ops.curveDerivation_mul (χ ξ) (w ξ)) _ hm
    refine ⟨T, ?_, hleib⟩
    intro x
    rw [hT]
    dsimp only [pull, parameterPullbackOperators, left, e, vec, D]

end HodgeAtoms
