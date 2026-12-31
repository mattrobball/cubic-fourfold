module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_connection

public section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

/-- The pulled-back connection operators at a parameter and product carried along an automorphism
`θ` of the coefficients are the carried operators. In the bulk directions the directions mix by
the matrix of `θ` on the bulk derivatives. -/
theorem parameterPullbackOperators_transport_aux
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (basis : J → H) (u u' : J → T)
    (s t : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (θ : T ≃ₐ[ℂ] T) (hz : θ z = z) (hu : ∀ l, u' l = θ (u l))
    (hs : ∀ (c : ℂ) x y, s (c • x) y = c • s x y)
    (ht : ∀ x y, t x y = θ.toLinearEquiv.rTensor H
      (s ((θ.toLinearEquiv.rTensor H).symm x) ((θ.toLinearEquiv.rTensor H).symm y)))
    {I : Type} [Fintype I] (j : I → {k : ℕ // 0 < k}) (P : Matrix I I ℂ)
    (hb : ∀ α x, ops.bulkDerivative (j α) (θ x) =
      θ (∑ β, P β α • ops.bulkDerivative (j β) x))
    (hc : ∀ χ w x, ops.curveDerivation χ w (θ x) = θ (ops.curveDerivation χ w x)) :
    (∀ α f, (parameterPullbackOperators T d ops basis u' t κ χ w).1 (j α)
        (θ.toLinearEquiv.lTensor H f) = θ.toLinearEquiv.lTensor H
          (∑ β, P β α • (parameterPullbackOperators T d ops basis u s κ χ w).1 (j β) f)) ∧
      ∀ ξ f, (parameterPullbackOperators T d ops basis u' t κ χ w).2 ξ
        (θ.toLinearEquiv.lTensor H f) = θ.toLinearEquiv.lTensor H
          ((parameterPullbackOperators T d ops basis u s κ χ w).2 ξ f) := by
  classical
  let E := θ.toLinearEquiv.lTensor H
  let S := TensorProduct.comm ℂ H T
  let R := θ.toLinearEquiv.rTensor H
  let uVec : H ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] u l
  let uVec' : H ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] u' l
  have huVec : uVec' = E uVec := by
    simp only [uVec', uVec, E, map_sum, LinearEquiv.lTensor_tmul, hu,
      AlgEquiv.toLinearEquiv_apply]
  have swap (v : H ⊗[ℂ] T) : S (E v) = R (S v) := by
    induction v using TensorProduct.inductionOn with
    | tmul => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have deriv (D : T →ₗ[ℂ] T) (hD : ∀ a, D (θ a) = θ (D a))
      (v : H ⊗[ℂ] T) :
      D.lTensor H (E v) = E (D.lTensor H v) := by
    induction v using TensorProduct.inductionOn with
    | tmul v a =>
      simp only [E, LinearEquiv.lTensor_tmul, LinearMap.lTensor_tmul,
        AlgEquiv.toLinearEquiv_apply]
      rw [hD]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
  have prod (v x : H ⊗[ℂ] T) :
      S.symm (t (S (E v)) (S (E x))) = E (S.symm (s (S v) (S x))) := by
    apply S.injective
    rw [S.apply_symm_apply, ht, swap, swap, swap, S.apply_symm_apply]
    change R (s (R.symm (R (S v))) (R.symm (R (S x)))) = _
    rw [R.symm_apply_apply, R.symm_apply_apply]
  have bulk_expand (v : J → T)
      (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
      (k : {k : ℕ // 0 < k}) (f : H ⊗[ℂ] T) :
      (parameterPullbackOperators T d ops basis v star κ χ w).1 k f =
        (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative k).lTensor H f +
          S.symm (star (S ((ops.bulkDerivative k).lTensor H
            (∑ l, basis l ⊗ₜ[ℂ] v l))) (S f)) := by
    rfl
  have curve_expand (v : J → T)
      (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
      (ξ : Ξ) (f : H ⊗[ℂ] T) :
      (parameterPullbackOperators T d ops basis v star κ χ w).2 ξ f =
        (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)).lTensor H f +
          S.symm (star (S (κ ξ ⊗ₜ[ℂ] (1 : T) +
            (ops.curveDerivation (χ ξ) (w ξ)).lTensor H
              (∑ l, basis l ⊗ₜ[ℂ] v l))) (S f)) := by
    rfl
  constructor
  · intro α f
    simp only [bulk_expand]
    change (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (j α)).lTensor H (E f) +
      S.symm (t (S ((ops.bulkDerivative (j α)).lTensor H uVec')) (S (E f))) =
        E (∑ β, P β α • ((LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (j β)).lTensor H f +
          S.symm (s (S ((ops.bulkDerivative (j β)).lTensor H uVec)) (S f))))
    rw [huVec]
    exact bulkLinear_connection_transport θ z hz (ops.bulkDerivative (j α))
      (fun β => ops.bulkDerivative (j β)) (fun β => P β α) (hb α) s t hs ht uVec f
  · intro ξ f
    have hzD : ∀ a, (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) (θ a) =
        θ ((LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) a) := by
      intro a
      change z * ops.curveDerivation (χ ξ) (w ξ) (θ a) =
        θ (z * ops.curveDerivation (χ ξ) (w ξ) a)
      rw [hc, map_mul, hz]
    have hκ : E (κ ξ ⊗ₜ[ℂ] (1 : T)) = κ ξ ⊗ₜ[ℂ] (1 : T) := by
      simp only [E, LinearEquiv.lTensor_tmul, map_one, AlgEquiv.toLinearEquiv_apply]
    have hparam : κ ξ ⊗ₜ[ℂ] (1 : T) +
          (ops.curveDerivation (χ ξ) (w ξ)).lTensor H (E uVec) =
        E (κ ξ ⊗ₜ[ℂ] (1 : T) +
          (ops.curveDerivation (χ ξ) (w ξ)).lTensor H uVec) := by
      rw [map_add, hκ, deriv _ (hc _ _) uVec]
    simp only [curve_expand]
    change (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)).lTensor H (E f) +
      S.symm (t (S (κ ξ ⊗ₜ[ℂ] (1 : T) +
        (ops.curveDerivation (χ ξ) (w ξ)).lTensor H uVec')) (S (E f))) =
        E ((LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)).lTensor H f +
          S.symm (s (S (κ ξ ⊗ₜ[ℂ] (1 : T) +
            (ops.curveDerivation (χ ξ) (w ξ)).lTensor H uVec)) (S f)))
    rw [huVec, deriv _ hzD f, hparam, prod, ← map_add]

end HodgeAtoms
