module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api

public section

open scoped TensorProduct BigOperators
open CategoryTheory

namespace HodgeAtoms

/-- Apply a finite coefficient chain rule to a tensor section, with multipliers on the left. -/
theorem rTensor_finite_chain
    {A B H I : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup H] [Module ℂ H]
    (σ : A →ₐ[ℂ] B) (S : Finset I) (w : I → B)
    (D : A →ₗ[ℂ] A) (E : I → A →ₗ[ℂ] A) (δ : B →ₗ[ℂ] B)
    (h : ∀ x, δ (σ x) = σ (D x) + ∑ i ∈ S, w i * σ (E i x))
    (s : A ⊗[ℂ] H) :
    δ.rTensor H (σ.toLinearMap.rTensor H s) =
      σ.toLinearMap.rTensor H (D.rTensor H s) +
        ∑ i ∈ S, w i • σ.toLinearMap.rTensor H ((E i).rTensor H s) := by
  induction s using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, h,
      TensorProduct.add_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
    abel

/-- Transport the quantum connection across a change of coefficient algebra without
lifting the target tangent field to a single derivation of the source. -/
theorem covariantDerivative_finite_chain
    {A B H I : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup H] [Module ℂ H]
    (σ : A →ₐ[ℂ] B) (S : Finset I) (w : I → B)
    (D : A →ₗ[ℂ] A) (E : I → A →ₗ[ℂ] A) (δ : B →ₗ[ℂ] B)
    (h : ∀ x, δ (σ x) = σ (D x) + ∑ i ∈ S, w i * σ (E i x))
    (z : A) (hz : ∀ i ∈ S, σ z * w i = w i * σ z)
    (starA : (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H))
    (starB : (B ⊗[ℂ] H) →+ (B ⊗[ℂ] H) →+ (B ⊗[ℂ] H))
    (hstar : ∀ x y, σ.toLinearMap.rTensor H (starA x y) =
      starB (σ.toLinearMap.rTensor H x) (σ.toLinearMap.rTensor H y))
    (hleft : ∀ (b : B) x y, starB (b • x) y = b • starB x y)
    (u s : A ⊗[ℂ] H) (c : H) :
    let F := σ.toLinearMap.rTensor H
    let up (d : A →ₗ[ℂ] A) (v : H) :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ d).rTensor H s +
        starA ((1 : A) ⊗ₜ[ℂ] v + d.rTensor H u) s
    ((LinearMap.mulLeft ℂ (σ z)) ∘ₗ δ).rTensor H (F s) +
      starB ((1 : B) ⊗ₜ[ℂ] c + δ.rTensor H (F u)) (F s) =
        F (up D c) + ∑ i ∈ S, w i • F (up (E i) 0) := by
  intro F up
  have hzD : ∀ a, σ z * δ (σ a) = σ (z * D a) + ∑ i ∈ S, w i * σ (z * E i a) := by
    intro a
    rw [h, mul_add, Finset.mul_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, ← mul_assoc, hz i hi, mul_assoc]
  have hdiff := rTensor_finite_chain σ S w ((LinearMap.mulLeft ℂ z) ∘ₗ D)
    (fun i => (LinearMap.mulLeft ℂ z) ∘ₗ E i) ((LinearMap.mulLeft ℂ (σ z)) ∘ₗ δ) hzD s
  have hsum (ys : I → B ⊗[ℂ] H) :
      starB (∑ i ∈ S, w i • ys i) (F s) = ∑ i ∈ S, w i • starB (ys i) (F s) := by
    change starB.flip (F s) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hleft _ _ _
  dsimp only [up, F]
  rw [hdiff, rTensor_finite_chain σ S w D E δ h u, ← add_assoc ((1 : B) ⊗ₜ[ℂ] c), map_add starB, AddMonoidHom.add_apply,
    hsum]
  simp only [map_add, AddMonoidHom.add_apply, TensorProduct.tmul_zero, zero_add, hstar, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one, smul_add, Finset.sum_add_distrib]
  abel


/-- The actual bulk or curve pullback along a finite chain rule, in coefficient-first
tensor order. In a bulk direction the unweighted derivative can be taken to be zero. -/
theorem parameterPullbackOperators_finite_chain
    {H I J : Type} [AddCommGroup H] [Module ℂ H] [Fintype J]
    (A B : AlgCat.{0} ℂ) (σ : A →ₐ[ℂ] B) [TopologicalSpace B]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (z : A) {zB a : B} (hz : σ z = zB) {Q : C → B} {b : {k : ℕ // 0 < k} → B}
    (ops : LaurentConeBulkOperators B C d zB a Q b)
    (basis : J → H) (u : J → A)
    (starA : (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H))
    (starB : (B ⊗[ℂ] H) →+ (B ⊗[ℂ] H) →+ (B ⊗[ℂ] H))
    (hstar : ∀ x y, σ.toLinearMap.rTensor H (starA x y) =
      starB (σ.toLinearMap.rTensor H x) (σ.toLinearMap.rTensor H y))
    (hleft : ∀ (r : B) x y, starB (r • x) y = r • starB x y)
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (weight : Ξ → ℂ)
    (S : Finset I) (w : I → B) (hc : ∀ i ∈ S, zB * w i = w i * zB)
    (D : A →ₗ[ℂ] A) (E : I → A →ₗ[ℂ] A) (s : A ⊗[ℂ] H) :
    let F := σ.toLinearMap.rTensor H
    let point := ∑ j, u j ⊗ₜ[ℂ] basis j
    let up (d₀ : A →ₗ[ℂ] A) (v : H) :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ d₀).rTensor H s +
        starA ((1 : A) ⊗ₜ[ℂ] v + d₀.rTensor H point) s
    let pull := parameterPullbackOperators B d ops basis (σ ∘ u) starB κ χ weight
    let y := TensorProduct.comm ℂ B H (F s)
    let correction := ∑ i ∈ S, w i • F (up (E i) 0)
    (∀ k, (∀ x, ops.bulkDerivative k (σ x) = σ (D x) + ∑ i ∈ S, w i * σ (E i x)) →
      TensorProduct.comm ℂ H B (pull.1 k y) = F (up D 0) + correction) ∧
    (∀ ξ, (∀ x, ops.curveDerivation (χ ξ) (weight ξ) (σ x) =
        σ (D x) + ∑ i ∈ S, w i * σ (E i x)) →
      TensorProduct.comm ℂ H B (pull.2 ξ y) = F (up D (κ ξ)) + correction) := by
  subst zB
  intro F point up pull y correction
  have hid : (AlgHom.id ℂ B).toLinearMap = LinearMap.id := rfl
  have spec := parameterPullbackOperators_specialize B B (AlgHom.id ℂ B) d (σ z)
    (zB := σ z) rfl ops basis (σ ∘ u) starB starB
    (by intro x y; simp only [hid, LinearMap.rTensor_id, LinearMap.id_apply]) κ χ weight
  have hp : TensorProduct.comm ℂ H B (∑ j, basis j ⊗ₜ[ℂ] (σ ∘ u) j) = F point := by
    simp only [point, F, map_sum, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, Function.comp_apply]
  have aux (δ : B →ₗ[ℂ] B) (v : H) (out : H ⊗[ℂ] B)
      (ho : ((LinearMap.mulLeft ℂ (σ z)) ∘ₗ δ).lTensor H y +
        TensorProduct.comm ℂ B H (starB (TensorProduct.comm ℂ H B
          (v ⊗ₜ[ℂ] (1 : B) + δ.lTensor H (∑ j, basis j ⊗ₜ[ℂ] (σ ∘ u) j)))
          (TensorProduct.comm ℂ H B y)) = out)
      (hd : ∀ x, δ (σ x) = σ (D x) + ∑ i ∈ S, w i * σ (E i x)) :
      TensorProduct.comm ℂ H B out = F (up D v) + correction := by
    rw [← ho, map_add, TensorProduct.comm_comm, ← LinearMap.rTensor_comm, map_add,
      TensorProduct.comm_tmul, ← LinearMap.rTensor_comm, hp]
    dsimp only [y]
    rw [TensorProduct.comm_comm]
    exact covariantDerivative_finite_chain σ S w D E δ hd z hc starA starB hstar hleft point s v
  constructor
  · intro k hd
    have ho := spec.1 k (ops.bulkDerivative k) (fun _ => rfl) y
    simp only [hid, LinearMap.lTensor_id, LinearMap.id_apply] at ho
    exact aux _ 0 _ ho hd
  · intro ξ hd
    have ho := spec.2 ξ (ops.curveDerivation (χ ξ) (weight ξ)) (fun _ => rfl) y
    simp only [hid, LinearMap.lTensor_id, LinearMap.id_apply] at ho
    exact aux _ (κ ξ) _ ho hd

end HodgeAtoms
