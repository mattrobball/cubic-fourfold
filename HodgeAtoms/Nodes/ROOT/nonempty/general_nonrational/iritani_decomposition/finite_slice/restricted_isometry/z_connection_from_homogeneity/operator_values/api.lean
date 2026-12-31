module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection

public section

open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

/-- Expanded value of `pullbackZConnection`: coefficient Euler term, graded-degree term,
star term in the Euler class, and star term in the derivative of the parameter vector. -/
theorem pullbackZConnection_apply
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J] (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : J → ⨁ n, V n) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    (f : (⨁ n, V n) ⊗[ℂ] T) :
    pullbackZConnection T d ops dim c₁ basis deg u star f =
      LinearMap.lTensor (⨁ n, V n) (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f +
        TensorProduct.map
          (DirectSum.toModule ℂ ℕ (⨁ n, V n)
            (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
          (LinearMap.mulLeft ℂ z) f -
        (TensorProduct.comm ℂ (⨁ n, V n) T).symm
          (star ((TensorProduct.comm ℂ (⨁ n, V n) T)
              (pullbackEulerField T c₁ basis deg u))
            ((TensorProduct.comm ℂ (⨁ n, V n) T) f)) +
        (TensorProduct.comm ℂ (⨁ n, V n) T).symm
          (star ((TensorProduct.comm ℂ (⨁ n, V n) T)
              (LinearMap.lTensor (⨁ n, V n) ops.zEuler
                (∑ l, basis l ⊗ₜ[ℂ] u l)))
            ((TensorProduct.comm ℂ (⨁ n, V n) T) f)) := by
  rfl

/-- Expanded value of the bulk component of `parameterPullbackOperators`. -/
theorem parameterPullbackOperators_bulk_apply
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (basis : J → H) (u : J → T)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (k : {k : ℕ // 0 < k}) (f : H ⊗[ℂ] T) :
    (parameterPullbackOperators T d ops basis u star κ χ w).1 k f =
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative k) f +
        (TensorProduct.comm ℂ H T).symm
          (star ((TensorProduct.comm ℂ H T)
              (LinearMap.lTensor H (ops.bulkDerivative k)
                (∑ l, basis l ⊗ₜ[ℂ] u l)))
            ((TensorProduct.comm ℂ H T) f)) := by
  rfl

/-- Expanded value of the curve component of `parameterPullbackOperators`. -/
theorem parameterPullbackOperators_curve_apply
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (basis : J → H) (u : J → T)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (ξ : Ξ) (f : H ⊗[ℂ] T) :
    (parameterPullbackOperators T d ops basis u star κ χ w).2 ξ f =
      LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) f +
        (TensorProduct.comm ℂ H T).symm
          (star ((TensorProduct.comm ℂ H T)
              (κ ξ ⊗ₜ[ℂ] (1 : T) +
                LinearMap.lTensor H (ops.curveDerivation (χ ξ) (w ξ))
                  (∑ l, basis l ⊗ₜ[ℂ] u l)))
            ((TensorProduct.comm ℂ H T) f)) := by
  rfl

/-- Multiplying the coefficient of a section by `b` on the left is the same as multiplying
the first factor of the star argument by `b` inside `star`, using left `T`-linearity of
`star`. -/
theorem lTensor_mulLeft_starU
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : AlgCat.{0} ℂ)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    (hstar : ∀ (t : T) f g, star (t • f) g = t • star f g)
    (b : T) (X f : H ⊗[ℂ] T) :
    LinearMap.lTensor H (LinearMap.mulLeft ℂ b)
        ((TensorProduct.comm ℂ H T).symm
          (star ((TensorProduct.comm ℂ H T) X) ((TensorProduct.comm ℂ H T) f))) =
      (TensorProduct.comm ℂ H T).symm
        (star ((TensorProduct.comm ℂ H T)
            (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) (LinearMap.mulLeft ℂ b) X))
          ((TensorProduct.comm ℂ H T) f)) := by
  let S := TensorProduct.comm ℂ H T
  have hswap : ∀ Y : T ⊗[ℂ] H,
      S.symm (b • Y) = LinearMap.lTensor H (LinearMap.mulLeft ℂ b) (S.symm Y) := by
    intro Y
    induction Y using TensorProduct.inductionOn with
    | add Y₁ Y₂ h₁ h₂ => simp [h₁, h₂]
    | tmul t h =>
        rw [TensorProduct.smul_tmul', smul_eq_mul]
        dsimp only [S]
        rw [TensorProduct.comm_symm]
        rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul]
        rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
  have hSX : S (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) (LinearMap.mulLeft ℂ b) X) = b • S X := by
    induction X using TensorProduct.inductionOn with
    | add X₁ X₂ h₁ h₂ => simp [h₁, h₂]
    | tmul h t =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply]
        dsimp only [S]
        rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul]
        rw [TensorProduct.smul_tmul', smul_eq_mul]
  change LinearMap.lTensor H (LinearMap.mulLeft ℂ b)
      (S.symm (star (S X) (S f))) =
    S.symm (star (S (TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) (LinearMap.mulLeft ℂ b) X)) (S f))
  rw [← hswap (star (S X) (S f)), ← hstar b (S X) (S f), ← hSX]

/-- The `T`-module scalar action of the image of a complex scalar on `T ⊗[ℂ] H` agrees with
its complex scalar action. -/
theorem algebraMap_smul_tensorProduct
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : AlgCat.{0} ℂ) (c : ℂ) (Y : T ⊗[ℂ] H) :
    (algebraMap ℂ T c) • Y = c • Y := by
  induction Y using TensorProduct.inductionOn with
  | add Y₁ Y₂ h₁ h₂ => simp [h₁, h₂]
  | tmul t h =>
      simp only [TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]

end HodgeAtoms
