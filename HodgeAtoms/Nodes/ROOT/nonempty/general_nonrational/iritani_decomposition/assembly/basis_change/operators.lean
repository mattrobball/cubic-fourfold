module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.basis_change.parameter_transport.api

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The pulled-back connection operators at a parameter and product carried along an automorphism
`θ` of the coefficients are the carried operators. In the bulk directions the directions mix by
the matrix of `θ` on the bulk derivatives. -/
theorem parameterPullbackOperators_transport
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
  apply parameterPullbackOperators_transport_aux <;> assumption

/-- The `z`-connection at a parameter and product carried along an automorphism `θ` of the
coefficients that commutes with the Euler operator of `z` is the carried `z`-connection. -/
theorem pullbackZConnection_transport
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : J → ⨁ n, V n) (deg : J → ℕ) (u u' : J → T)
    (s t : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    (θ : T ≃ₐ[ℂ] T) (hz : θ z = z) (hu : ∀ l, u' l = θ (u l))
    (ht : ∀ x y, t x y = θ.toLinearEquiv.rTensor (⨁ n, V n)
      (s ((θ.toLinearEquiv.rTensor (⨁ n, V n)).symm x)
        ((θ.toLinearEquiv.rTensor (⨁ n, V n)).symm y)))
    (he : ∀ x, ops.zEuler (θ x) = θ (ops.zEuler x)) (f : (⨁ n, V n) ⊗[ℂ] T) :
    pullbackZConnection T d ops dim c₁ basis deg u' t (θ.toLinearEquiv.lTensor _ f) =
      θ.toLinearEquiv.lTensor _ (pullbackZConnection T d ops dim c₁ basis deg u s f) := by
  classical
  have hD : ∀ x, θ.toAlgHom (ops.zEuler x) = ops.zEuler (θ.toAlgHom x) := by
    intro x
    simpa only [AlgEquiv.toAlgHom_apply] using (he x).symm
  have hstar : ∀ x y, θ.toAlgHom.toLinearMap.rTensor (⨁ n, V n) (s x y) =
      t (θ.toAlgHom.toLinearMap.rTensor (⨁ n, V n) x)
        (θ.toAlgHom.toLinearMap.rTensor (⨁ n, V n) y) := by
    intro x y
    have h := ht (θ.toLinearEquiv.rTensor (⨁ n, V n) x)
      (θ.toLinearEquiv.rTensor (⨁ n, V n) y)
    simp only [LinearEquiv.symm_apply_apply] at h
    rw [AlgEquiv.toAlgHom_toLinearMap]
    exact h.symm
  have hspec := pullbackZConnection_specialize
    (V := V) (J := J) (A := T) (B := T) (C := C)
    (z := z) (a := a) (Q := Q) (b := b) (z' := z) (a' := a) (Q' := Q) (b' := b)
    (φ := θ.toAlgHom) (d := d) (hz' := hz) (opsA := ops) (opsB := ops) (hD := hD)
    (dim := dim) (c₁ := c₁) (basis := basis) (deg := deg) (u := u)
    (starA := s) (starB := t) (hstar := hstar) (s := f)
  rw [AlgEquiv.toAlgHom_toLinearMap] at hspec
  have hu' : u' = θ.toAlgHom ∘ u := by
    funext l
    simpa only [Function.comp_apply, AlgEquiv.toAlgHom_apply] using hu l
  rw [hu']
  exact hspec.symm

end HodgeAtoms
