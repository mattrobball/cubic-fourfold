module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.operator_values.api
import Mathlib.Tactic.Abel

public section

open CategoryTheory
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

/-- The pulled back `z`-connection is additive and satisfies the twisted Leibniz rule for
multiplication by an element of the coefficient algebra, assuming that `z` commutes with every
coefficient and the star product is linear in its second argument. -/
theorem finiteSlice_z_leibniz
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J] (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : J → ⨁ n, V n) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    (hz : ∀ t : T, z * t = t * z)
    (hstar : ∀ (t : T) (f g : T ⊗[ℂ] (⨁ n, V n)), star f (t • g) = t • star f g) :
    let H := ⨁ n, V n
    let e : H ⊗[ℂ] T ≃ₗ[ℂ] T ⊗[ℂ] H := TensorProduct.comm ℂ H T
    let Z := pullbackZConnection T d ops dim c₁ basis deg u star
    ∃ L : (H ⊗[ℂ] T) →+ (H ⊗[ℂ] T),
      (∀ x, L x = Z x) ∧
      ∀ (a : T) (x : H ⊗[ℂ] T),
        e (L (e.symm (a • e x))) = (z * ops.zEuler a) • e x + a • e (L x) := by
  classical
  intro H e Z
  have hZ_add : ∀ x y : H ⊗[ℂ] T, Z (x + y) = Z x + Z y := by
    intro x y
    simp only [Z, pullbackZConnection_apply, map_add]
    abel
  have hZ_zero : Z 0 = 0 := by
    simp only [Z, pullbackZConnection_apply, map_zero, add_zero, sub_zero]
  let L : (H ⊗[ℂ] T) →+ (H ⊗[ℂ] T) :=
    { toFun := Z
      map_add' := hZ_add
      map_zero' := hZ_zero }
  refine ⟨L, fun x => rfl, ?_⟩
  intro a x
  change e (Z (e.symm (a • e x))) = (z * ops.zEuler a) • e x + a • e (Z x)
  refine TensorProduct.inductionOn x ?_ ?_
  · intro h t
    have h_e_tmul (s : T) : e (h ⊗ₜ[ℂ] s) = s ⊗ₜ[ℂ] h := by
      dsimp only [e]
      rw [TensorProduct.comm_tmul]
    have hxin : e.symm (a • e (h ⊗ₜ[ℂ] t)) = h ⊗ₜ[ℂ] (a * t) := by
      dsimp only [e]
      rw [TensorProduct.comm_tmul]
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      rw [TensorProduct.comm_symm, TensorProduct.comm_tmul]
    have hZ_expand : ∀ (h : H) (s : T),
        Z (h ⊗ₜ[ℂ] s) =
          LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) (h ⊗ₜ[ℂ] s) +
          TensorProduct.map
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
            (LinearMap.mulLeft ℂ z) (h ⊗ₜ[ℂ] s) -
          e.symm
            (star (e (pullbackEulerField T c₁ basis deg u)) (e (h ⊗ₜ[ℂ] s))) +
          e.symm
            (star (e (LinearMap.lTensor H ops.zEuler
                (∑ l, basis l ⊗ₜ[ℂ] u l))) (e (h ⊗ₜ[ℂ] s))) := by
      intro h s
      simpa only [Z, H, e] using
        pullbackZConnection_apply T d ops dim c₁ basis deg u star (h ⊗ₜ[ℂ] s)
    have h_expand : ∀ (h : H) (s : T),
        e (Z (h ⊗ₜ[ℂ] s)) =
          e (LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) (h ⊗ₜ[ℂ] s)) +
          e (TensorProduct.map
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
            (LinearMap.mulLeft ℂ z) (h ⊗ₜ[ℂ] s)) -
          star (e (pullbackEulerField T c₁ basis deg u)) (e (h ⊗ₜ[ℂ] s)) +
          star (e (LinearMap.lTensor H ops.zEuler
              (∑ l, basis l ⊗ₜ[ℂ] u l))) (e (h ⊗ₜ[ℂ] s)) := by
      intro h s
      rw [hZ_expand h s]
      simp only [map_add, map_sub, LinearEquiv.apply_symm_apply]
    have hT1 (s : T) :
        e (LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) (h ⊗ₜ[ℂ] s)) =
          (z * ops.zEuler s) ⊗ₜ[ℂ] h := by
      rw [LinearMap.lTensor_tmul]
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      dsimp only [e]
      rw [TensorProduct.comm_tmul]
    have hT2 (s : T) :
        e (TensorProduct.map
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
            (LinearMap.mulLeft ℂ z) (h ⊗ₜ[ℂ] s)) =
          (z * s) ⊗ₜ[ℂ]
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n) h) := by
      rw [TensorProduct.map_tmul]
      simp only [LinearMap.mulLeft_apply]
      dsimp only [e]
      rw [TensorProduct.comm_tmul]
    have hT1_step :
        e (LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler)
            (h ⊗ₜ[ℂ] (a * t))) =
          (z * ops.zEuler a) • e (h ⊗ₜ[ℂ] t) +
            a • e (LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler)
              (h ⊗ₜ[ℂ] t)) := by
      rw [hT1 (a * t), hT1 t, h_e_tmul t]
      simp only [TensorProduct.smul_tmul', smul_eq_mul]
      rw [ops.zEuler_mul, mul_add, TensorProduct.add_tmul]
      congr 1
      · rw [← mul_assoc]
      · rw [← mul_assoc, hz a, mul_assoc]
    have hT2_step :
        e (TensorProduct.map
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
            (LinearMap.mulLeft ℂ z) (h ⊗ₜ[ℂ] (a * t))) =
          a • e (TensorProduct.map
            (DirectSum.toModule ℂ ℕ H
              (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
            (LinearMap.mulLeft ℂ z) (h ⊗ₜ[ℂ] t)) := by
      rw [hT2 (a * t), hT2 t]
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      congr 1
      rw [← mul_assoc, hz a, mul_assoc]
    have hT3_step :
        star (e (pullbackEulerField T c₁ basis deg u)) (e (h ⊗ₜ[ℂ] (a * t))) =
          a • star (e (pullbackEulerField T c₁ basis deg u)) (e (h ⊗ₜ[ℂ] t)) := by
      rw [h_e_tmul (a * t), h_e_tmul t]
      rw [← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact hstar a _ _
    have hT4_step :
        star (e (LinearMap.lTensor H ops.zEuler
            (∑ l, basis l ⊗ₜ[ℂ] u l))) (e (h ⊗ₜ[ℂ] (a * t))) =
          a • star (e (LinearMap.lTensor H ops.zEuler
            (∑ l, basis l ⊗ₜ[ℂ] u l))) (e (h ⊗ₜ[ℂ] t)) := by
      rw [h_e_tmul (a * t), h_e_tmul t]
      rw [← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact hstar a _ _
    rw [hxin, h_expand h (a * t), h_expand h t,
      hT1_step, hT2_step, hT3_step, hT4_step]
    simp only [smul_add, smul_sub]
    abel
  · intro x y hx hy
    simp only [map_add, hZ_add, smul_add]
    rw [hx, hy]
    abel

/-- The grading connection is additive with scalar derivation z times the Euler derivation
when the Euler field acts linearly on the left module and the parameter is z-independent. -/
theorem pullbackZConnection_leibniz
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J] (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : J → ⨁ n, V n) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    (hz : ∀ t : T, z * t = t * z) (hu : ∀ l, ops.zEuler (u l) = 0)
    (he : ∀ (c : T) y, star ((TensorProduct.comm ℂ (⨁ n, V n) T)
      (pullbackEulerField T c₁ basis deg u)) (c • y) =
        c • star ((TensorProduct.comm ℂ (⨁ n, V n) T)
          (pullbackEulerField T c₁ basis deg u)) y) :
    let H := ⨁ n, V n
    let e := TensorProduct.comm ℂ H T
    ∃ Z : H ⊗[ℂ] T →+ H ⊗[ℂ] T,
      (∀ x, Z x = pullbackZConnection T d ops dim c₁ basis deg u star x) ∧
      ∀ (c : T) x, e (Z (e.symm (c • e x))) =
        (z * ops.zEuler c) • e x + c • e (Z x) := by
  intro H e
  have hzero : LinearMap.lTensor H ops.zEuler (∑ l, basis l ⊗ₜ[ℂ] u l) = 0 := by
    simp only [map_sum, LinearMap.lTensor_tmul, hu, TensorProduct.tmul_zero, Finset.sum_const_zero]
  let Z : H ⊗[ℂ] T →+ H ⊗[ℂ] T :=
    { toFun := pullbackZConnection T d ops dim c₁ basis deg u star
      map_zero' := by simp only [pullbackZConnection_apply, map_zero, zero_add, sub_zero]
      map_add' := by
        intro x y
        simp only [pullbackZConnection_apply, map_add]
        abel }
  refine ⟨Z, fun _ => rfl, ?_⟩
  intro c x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    abel
  | tmul v t =>
    have hzt : z * (c * t) = c * (z * t) := by rw [← mul_assoc, hz c, mul_assoc]
    have hder : z * ops.zEuler (c * t) =
        z * ops.zEuler c * t + c * (z * ops.zEuler t) := by
      rw [ops.zEuler_mul, mul_add, ← mul_assoc, ← mul_assoc z c, hz c, mul_assoc c]
    change e (pullbackZConnection T d ops dim c₁ basis deg u star (e.symm (c • e _))) =
      _ + c • e (pullbackZConnection T d ops dim c₁ basis deg u star _)
    dsimp only [e, H] at hzero ⊢
    simp only [pullbackZConnection_apply, hzero, map_zero, AddMonoidHom.zero_apply, add_zero,
      map_sub, map_add, LinearEquiv.apply_symm_apply, TensorProduct.comm_tmul,
      LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, TensorProduct.map_tmul, smul_sub, smul_add]
    rw [he, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.comm_symm_tmul]
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, hzt, hder, TensorProduct.add_tmul]
    abel

end HodgeAtoms
