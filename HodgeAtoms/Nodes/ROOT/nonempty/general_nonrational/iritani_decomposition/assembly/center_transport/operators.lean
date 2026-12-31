module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The pulled-back connection operators do not change under an isomorphism `ε` of the
cohomology factor that carries the basis, the product and the divisor classes. -/
theorem parameterPullbackOperators_congr
    {H H' : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
    {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (ε : H ≃ₗ[ℂ] H') (basis : J → H) (basis' : J → H') (hbasis : ∀ l, basis' l = ε (basis l))
    (u : J → T)
    (s : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    (t : (T ⊗[ℂ] H') →+ (T ⊗[ℂ] H') →+ (T ⊗[ℂ] H'))
    (ht : ∀ x y, t x y = ε.lTensor T (s ((ε.lTensor T).symm x) ((ε.lTensor T).symm y)))
    {Ξ : Type} (κ : Ξ → H) (κ' : Ξ → H') (hκ : ∀ ξ, κ' ξ = ε (κ ξ))
    (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) :
    (∀ k f, (parameterPullbackOperators T d ops basis' u t κ' χ w).1 k (ε.rTensor T f) =
        ε.rTensor T ((parameterPullbackOperators T d ops basis u s κ χ w).1 k f)) ∧
      ∀ ξ f, (parameterPullbackOperators T d ops basis' u t κ' χ w).2 ξ (ε.rTensor T f) =
        ε.rTensor T ((parameterPullbackOperators T d ops basis u s κ χ w).2 ξ f) := by
  have hcomm₁ : ∀ g : H ⊗[ℂ] T,
      (TensorProduct.comm ℂ H' T) (ε.rTensor T g) =
        ε.lTensor T ((TensorProduct.comm ℂ H T) g) := by
    intro g
    induction g using TensorProduct.inductionOn with
    | tmul h t =>
        rw [LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
          LinearEquiv.lTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomm₂ : ∀ g : T ⊗[ℂ] H,
      (TensorProduct.comm ℂ T H') (ε.lTensor T g) =
        ε.rTensor T ((TensorProduct.comm ℂ T H) g) := by
    intro g
    induction g using TensorProduct.inductionOn with
    | tmul t h =>
        rw [LinearEquiv.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
          LinearEquiv.rTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hstarU : ∀ (a : H ⊗[ℂ] T) (a' : H' ⊗[ℂ] T), a' = ε.rTensor T a →
      ∀ (g : H ⊗[ℂ] T),
        (TensorProduct.comm ℂ H' T).symm
            (t ((TensorProduct.comm ℂ H' T) a')
              ((TensorProduct.comm ℂ H' T) (ε.rTensor T g))) =
          ε.rTensor T ((TensorProduct.comm ℂ H T).symm
            (s ((TensorProduct.comm ℂ H T) a) ((TensorProduct.comm ℂ H T) g))) := by
    intro a a' ha g
    subst ha
    rw [hcomm₁ a, hcomm₁ g, ht, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      TensorProduct.comm_symm, TensorProduct.comm_symm, hcomm₂]
  have hlTensor : ∀ (D : T →ₗ[ℂ] T),
      LinearMap.lTensor H' D (∑ l, basis' l ⊗ₜ[ℂ] u l) =
        ε.rTensor T (LinearMap.lTensor H D (∑ l, basis l ⊗ₜ[ℂ] u l)) := by
    intro D
    have huvec : (∑ l, basis' l ⊗ₜ[ℂ] u l) = ∑ l, ε (basis l) ⊗ₜ[ℂ] u l :=
      Finset.sum_congr rfl fun l _ => by rw [hbasis l]
    rw [huvec]
    simp [map_sum, LinearMap.lTensor_tmul, LinearEquiv.rTensor_tmul]
  have key1 : ∀ (D : T →ₗ[ℂ] T) (g : H ⊗[ℂ] T),
      LinearMap.lTensor H' D (ε.rTensor T g) =
        ε.rTensor T (LinearMap.lTensor H D g) := by
    intro D g
    induction g using TensorProduct.inductionOn with
    | tmul x y => simp [LinearMap.lTensor_tmul, LinearEquiv.rTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨?_, ?_⟩
  · intro k f
    unfold parameterPullbackOperators
    dsimp only
    rw [key1 (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative k) f,
      hstarU _ _ (hlTensor (ops.bulkDerivative k)) f]
    simp only [map_add]
  · intro ξ f
    unfold parameterPullbackOperators
    dsimp only
    have ha : (κ' ξ ⊗ₜ[ℂ] (1 : T) +
          LinearMap.lTensor H' (ops.curveDerivation (χ ξ) (w ξ)) (∑ l, basis' l ⊗ₜ[ℂ] u l)) =
        ε.rTensor T (κ ξ ⊗ₜ[ℂ] (1 : T) +
          LinearMap.lTensor H (ops.curveDerivation (χ ξ) (w ξ)) (∑ l, basis l ⊗ₜ[ℂ] u l)) := by
      rw [map_add, LinearEquiv.rTensor_tmul, hκ ξ, hlTensor _]
    rw [key1 (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ)) f, hstarU _ _ ha f]
    simp only [map_add]

/-- The `z`-connection does not change under an isomorphism `ε` of the cohomology that keeps
degrees and carries the basis, the product and the first Chern class. -/
theorem pullbackZConnection_congr
    {V V' : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    [∀ n, AddCommGroup (V' n)] [∀ n, Module ℂ (V' n)]
    {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (e : ∀ n, V n ≃ₗ[ℂ] V' n) (ε : (⨁ n, V n) ≃ₗ[ℂ] ⨁ n, V' n)
    (hε : ∀ n x, ε (DirectSum.of V n x) = DirectSum.of V' n (e n x))
    (c₁ : ⨁ n, V n) (c₁' : ⨁ n, V' n) (hc : c₁' = ε c₁)
    (basis : J → ⨁ n, V n) (basis' : J → ⨁ n, V' n) (hbasis : ∀ l, basis' l = ε (basis l))
    (deg : J → ℕ) (u : J → T)
    (s : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    (t : (T ⊗[ℂ] (⨁ n, V' n)) →+ (T ⊗[ℂ] (⨁ n, V' n)) →+ (T ⊗[ℂ] (⨁ n, V' n)))
    (ht : ∀ x y, t x y = ε.lTensor T (s ((ε.lTensor T).symm x) ((ε.lTensor T).symm y)))
    (f : (⨁ n, V n) ⊗[ℂ] T) :
    pullbackZConnection T d ops dim c₁' basis' deg u t (ε.rTensor T f) =
      ε.rTensor T (pullbackZConnection T d ops dim c₁ basis deg u s f) := by
  have hcomm₁ : ∀ g : (⨁ n, V n) ⊗[ℂ] T,
      (TensorProduct.comm ℂ (⨁ n, V' n) T) (ε.rTensor T g) =
        ε.lTensor T ((TensorProduct.comm ℂ (⨁ n, V n) T) g) := by
    intro g
    induction g using TensorProduct.inductionOn with
    | tmul h t =>
        rw [LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
          LinearEquiv.lTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomm₂ : ∀ g : T ⊗[ℂ] (⨁ n, V n),
      (TensorProduct.comm ℂ T (⨁ n, V' n)) (ε.lTensor T g) =
        ε.rTensor T ((TensorProduct.comm ℂ T (⨁ n, V n)) g) := by
    intro g
    induction g using TensorProduct.inductionOn with
    | tmul t h =>
        rw [LinearEquiv.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
          LinearEquiv.rTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hstarU : ∀ (a : (⨁ n, V n) ⊗[ℂ] T) (a' : (⨁ n, V' n) ⊗[ℂ] T),
      a' = ε.rTensor T a → ∀ (g : (⨁ n, V n) ⊗[ℂ] T),
        (TensorProduct.comm ℂ (⨁ n, V' n) T).symm
            (t ((TensorProduct.comm ℂ (⨁ n, V' n) T) a')
              ((TensorProduct.comm ℂ (⨁ n, V' n) T) (ε.rTensor T g))) =
          ε.rTensor T ((TensorProduct.comm ℂ (⨁ n, V n) T).symm
            (s ((TensorProduct.comm ℂ (⨁ n, V n) T) a)
              ((TensorProduct.comm ℂ (⨁ n, V n) T) g))) := by
    intro a a' ha g
    subst ha
    rw [hcomm₁ a, hcomm₁ g, ht, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      TensorProduct.comm_symm, TensorProduct.comm_symm, hcomm₂]
  have hlTensor : ∀ (D : T →ₗ[ℂ] T),
      LinearMap.lTensor (⨁ n, V' n) D (∑ l, basis' l ⊗ₜ[ℂ] u l) =
        ε.rTensor T (LinearMap.lTensor (⨁ n, V n) D (∑ l, basis l ⊗ₜ[ℂ] u l)) := by
    intro D
    have huvec : (∑ l, basis' l ⊗ₜ[ℂ] u l) = ∑ l, ε (basis l) ⊗ₜ[ℂ] u l :=
      Finset.sum_congr rfl fun l _ => by rw [hbasis l]
    rw [huvec]
    simp [map_sum, LinearMap.lTensor_tmul, LinearEquiv.rTensor_tmul]
  have hμ : ∀ x : ⨁ n, V n,
      DirectSum.toModule ℂ ℕ (⨁ n, V' n)
          (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V' n) (ε x) =
        ε (DirectSum.toModule ℂ ℕ (⨁ n, V n)
          (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n) x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n x =>
        rw [hε n x,
          show DirectSum.of V n x = DirectSum.lof ℂ ℕ V n x from (DirectSum.lof_eq_of ℂ ℕ V n x).symm,
          show DirectSum.of V' n (e n x) = DirectSum.lof ℂ ℕ V' n (e n x) from
            (DirectSum.lof_eq_of ℂ ℕ V' n (e n x)).symm,
          DirectSum.toModule_lof, DirectSum.toModule_lof,
          LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
        congr 1
        rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, hε n x]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hmapμ : ∀ g : (⨁ n, V n) ⊗[ℂ] T,
      TensorProduct.map
          (DirectSum.toModule ℂ ℕ (⨁ n, V' n)
            (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V' n))
          (LinearMap.mulLeft ℂ z) (ε.rTensor T g) =
        ε.rTensor T (TensorProduct.map
          (DirectSum.toModule ℂ ℕ (⨁ n, V n)
            (fun n => ((n : ℂ) / 2 - (dim : ℂ) / 2) • DirectSum.lof ℂ ℕ V n))
          (LinearMap.mulLeft ℂ z) g) := by
    intro g
    induction g using TensorProduct.inductionOn with
    | tmul x t =>
        simp [TensorProduct.map_tmul, LinearEquiv.rTensor_tmul, hμ x, LinearMap.mulLeft_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have key1 : ∀ (D : T →ₗ[ℂ] T) (g : (⨁ n, V n) ⊗[ℂ] T),
      LinearMap.lTensor (⨁ n, V' n) D (ε.rTensor T g) =
        ε.rTensor T (LinearMap.lTensor (⨁ n, V n) D g) := by
    intro D g
    induction g using TensorProduct.inductionOn with
    | tmul x y => simp [LinearMap.lTensor_tmul, LinearEquiv.rTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have heuler : pullbackEulerField T c₁' basis' deg u =
      ε.rTensor T (pullbackEulerField T c₁ basis deg u) := by
    rw [pullbackEulerField_def, pullbackEulerField_def]
    simp only [map_add, map_sum, LinearEquiv.rTensor_tmul, hc, hbasis]
  unfold pullbackZConnection
  dsimp only
  rw [key1 (LinearMap.mulLeft ℂ z ∘ₗ ops.zEuler) f, hmapμ f,
    hstarU _ _ heuler f, hstarU _ _ (hlTensor ops.zEuler) f]
  simp only [map_add, map_sub]

end HodgeAtoms

