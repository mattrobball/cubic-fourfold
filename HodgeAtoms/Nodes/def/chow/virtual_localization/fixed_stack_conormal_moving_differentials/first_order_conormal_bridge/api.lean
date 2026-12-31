module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

section FirstOrderConormalBridgeApi

universe u
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] (I : Ideal B)
variable {Λ : Type u} [AddCommGroup Λ] [DecidableEq Λ]

local instance firstOrderAlgebraQuotientApi : Algebra (B ⧸ I ^ 2) (B ⧸ I) :=
  (Ideal.quotientMap I (RingHom.id B)
    ((Ideal.pow_le_self (show 2 ≠ 0 by norm_num)).trans_eq (Ideal.comap_id I).symm)).toAlgebra

local instance firstOrderBModuleApi :
    Module B ((B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k]) :=
  Module.compHom _ (algebraMap B (B ⧸ I ^ 2))

local instance firstOrderSMulCommClassApi :
    SMulCommClass B B ((B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k]) where
  smul_comm c b p := by
    induction p using TensorProduct.inductionOn with
    | add x y hx hy =>
        have e1 : b • (x + y) = b • x + b • y := smul_add _ _ _
        have e2 : c • (b • x + b • y) = c • b • x + c • b • y := smul_add _ _ _
        have e3 : c • (x + y) = c • x + c • y := smul_add _ _ _
        have e4 : b • (c • x + c • y) = b • c • x + b • c • y := smul_add _ _ _
        rw [e1, e2, e3, e4, hx, hy]
    | tmul a ω =>
        show algebraMap B (B ⧸ I ^ 2) c • (algebraMap B (B ⧸ I ^ 2) b • (a ⊗ₜ[B ⧸ I ^ 2] ω)) =
          algebraMap B (B ⧸ I ^ 2) b • (algebraMap B (B ⧸ I ^ 2) c • (a ⊗ₜ[B ⧸ I ^ 2] ω))
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        ring

theorem firstOrderKaehlerMapTo_apply (ω : Ω[B⁄k]) :
    firstOrderKaehlerMapTo (k := k) I ω =
      (1 : B ⧸ I) ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω := by rfl
theorem firstOrderPullbackKaehlerTo_tmul (a : B ⧸ I) (ω : Ω[B⁄k]) :
    firstOrderPullbackKaehlerTo (k := k) I (a ⊗ₜ[B] ω) =
      a ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω := by rfl

theorem firstOrderPullbackKaehlerTo_D (y : B) :
    firstOrderPullbackKaehlerTo (k := k) I ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B y) =
      (1 : B ⧸ I) ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.D k (B ⧸ I ^ 2) (Ideal.Quotient.mk (I ^ 2) y) := by
  rw [firstOrderPullbackKaehlerTo_tmul, KaehlerDifferential.map_D, Ideal.Quotient.algebraMap_eq]
theorem firstOrderConormalMap_toCotangent (y : I) :
    firstOrderConormalMap (k := k) I (I.toCotangent y) =
      (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (y : B) := by rfl
@[simp]
theorem firstOrderConormalDiffLinear_toCotangent (y : I) :
    firstOrderConormalDiffLinear (k := k) I (I.toCotangent y) =
      (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (y : B) := by rfl
/-- If `B ⧸ I ^ 2` carries a split-torus comodule structure whose fixed-point ideal is
`firstOrderIdeal I`, then the conormal differential `I / I² → (B ⧸ I) ⊗[B] Ω[B⁄k]` is
injective. -/
theorem firstOrder_conormalDiff_injective_of_comodule
    [TauCeti.ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I) :
    Function.Injective (firstOrderConormalMap (k := k) I) := by
  rw [← movingIdeal_comoduleWeightSubmodule_eq_fixedPointIdeal (k := k)
    (B := B ⧸ I ^ 2) (Λ := Λ)] at hI
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B ⧸ I ^ 2)
  intro x₁ x₂ hx
  obtain ⟨⟨y₁, hy₁⟩, rfl⟩ := Ideal.toCotangent_surjective I x₁
  obtain ⟨⟨y₂, hy₂⟩, rfl⟩ := Ideal.toCotangent_surjective I x₂
  rw [firstOrderConormalMap_toCotangent, firstOrderConormalMap_toCotangent] at hx
  have h1 : (1 : B ⧸ I) ⊗ₜ[B ⧸ I ^ 2]
        KaehlerDifferential.D k (B ⧸ I ^ 2) (Ideal.Quotient.mk (I ^ 2) y₁) =
      (1 : B ⧸ I) ⊗ₜ[B ⧸ I ^ 2]
        KaehlerDifferential.D k (B ⧸ I ^ 2) (Ideal.Quotient.mk (I ^ 2) y₂) := by
    have e := congrArg (firstOrderPullbackKaehlerTo (k := k) I) hx
    rwa [firstOrderPullbackKaehlerTo_D, firstOrderPullbackKaehlerTo_D] at e
  have hmem₁ : Ideal.Quotient.mk (I ^ 2) y₁ ∈
      movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) := by
    rw [hI]
    exact Ideal.mem_map_of_mem _ hy₁
  have hmem₂ : Ideal.Quotient.mk (I ^ 2) y₂ ∈
      movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) := by
    rw [hI]
    exact Ideal.mem_map_of_mem _ hy₂
  let eQ : ((B ⧸ I ^ 2) ⧸ movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)))
        ≃ₐ[B ⧸ I ^ 2] (B ⧸ I) :=
    (Ideal.quotientEquivAlgOfEq (B ⧸ I ^ 2) hI).trans
      ((Ideal.quotientEquivAlgOfEq (B ⧸ I ^ 2)
        (ker_algebraMap_firstOrderAlgebraQuotient I).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId (B ⧸ I ^ 2) (B ⧸ I))
          (fun a => by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
            exact ⟨Ideal.Quotient.mk (I ^ 2) b, rfl⟩)))
  have h2 : (1 : (B ⧸ I ^ 2) ⧸ movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)))
        ⊗ₜ[B ⧸ I ^ 2]
        KaehlerDifferential.D k (B ⧸ I ^ 2) (Ideal.Quotient.mk (I ^ 2) y₁) =
      (1 : (B ⧸ I ^ 2) ⧸ movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)))
        ⊗ₜ[B ⧸ I ^ 2]
        KaehlerDifferential.D k (B ⧸ I ^ 2) (Ideal.Quotient.mk (I ^ 2) y₂) := by
    have e := congrArg (TensorProduct.map eQ.symm.toLinearMap LinearMap.id) h1
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul] at e
    rw [show eQ.symm.toLinearMap (1 : B ⧸ I) =
        (1 : (B ⧸ I ^ 2) ⧸ movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2))) from
        map_one eQ.symm] at e
    exact e
  have hcot : (movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2))).toCotangent
        ⟨Ideal.Quotient.mk (I ^ 2) y₁, hmem₁⟩ =
      (movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2))).toCotangent
        ⟨Ideal.Quotient.mk (I ^ 2) y₂, hmem₂⟩ := by
    apply movingIdeal_conormalDiff_injective
    rw [movingIdealCotangentToTensorUnit_toCotangent,
      movingIdealCotangentToTensorUnit_toCotangent]
    exact h2
  have hsq : Ideal.Quotient.mk (I ^ 2) y₁ - Ideal.Quotient.mk (I ^ 2) y₂ ∈
      (movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2))) ^ 2 :=
    (Ideal.toCotangent_eq _).mp hcot
  rw [hI, firstOrderIdeal_sq_eq_bot, Ideal.mem_bot, sub_eq_zero, Ideal.Quotient.eq] at hsq
  exact (Ideal.toCotangent_eq _).mpr hsq
/-- For any `r : B`, `b : B`, the tensor `r • (1 ⊗ₜ D k B b)` splits as a conormal element
plus its `P''`-image. -/
theorem ker_weightProj_one_step
    [TauCeti.ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I)
    (P'' : (B ⧸ I) ⊗[B] Ω[B⁄k] →ₗ[B ⧸ I] (B ⧸ I) ⊗[B] Ω[B⁄k])
    (hP'' : ∀ b b₀ : B,
      Ideal.Quotient.mk (I ^ 2) b₀ =
        TauCeti.Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) 1
          (Ideal.Quotient.mk (I ^ 2) b) →
      P'' ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b) =
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b₀)
    (r b : B) :
    ∃ c : I.Cotangent,
      r • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b) =
        firstOrderConormalDiffLinear (k := k) I c +
          P'' (r • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b)) := by
  obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2)
    (TauCeti.Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) 1
      (Ideal.Quotient.mk (I ^ 2) b))
  have hy : b - b₀ ∈ I :=
    sub_mem_of_mk_eq_weightProj_one (k := k) (B := B) (I := I) (Λ := Λ) hI hb₀
  refine ⟨r • I.toCotangent ⟨b - b₀, hy⟩, ?_⟩
  have hPb : P'' (r • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b)) =
      r • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b₀) := by
    have hc : r • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b) =
        algebraMap B (B ⧸ I) r • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b) := by rfl
    rw [hc, map_smul, hP'' b b₀ hb₀]
    rfl
  rw [map_smul, firstOrderConormalDiffLinear_toCotangent, hPb, map_sub,
    TensorProduct.tmul_sub, smul_sub, sub_add_cancel]
/-- Elements of `(B ⧸ I) ⊗[B] Ω[B⁄k]` annihilated by any endomorphism satisfying the
`hP''` property lie in the range of the conormal differential. -/
theorem firstOrder_ker_weightProj_one_le_range_of_comodule
    [TauCeti.ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I)
    (P'' : (B ⧸ I) ⊗[B] Ω[B⁄k] →ₗ[B ⧸ I] (B ⧸ I) ⊗[B] Ω[B⁄k])
    (hP'' : ∀ b b₀ : B,
      Ideal.Quotient.mk (I ^ 2) b₀ =
        TauCeti.Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) 1
          (Ideal.Quotient.mk (I ^ 2) b) →
      P'' ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b) =
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b₀)
    {u : (B ⧸ I) ⊗[B] Ω[B⁄k]} (hu : P'' u = 0) :
    ∃ c : I.Cotangent, firstOrderConormalDiffLinear (k := k) I c = u := by
  have hStep := ker_weightProj_one_step (k := k) (B := B) (I := I) (Λ := Λ) hI P'' hP''
  have hInd : ∀ u : (B ⧸ I) ⊗[B] Ω[B⁄k], ∃ c : I.Cotangent,
      u = firstOrderConormalDiffLinear (k := k) I c + P'' u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add x y hx hy =>
        obtain ⟨c₁, hc₁⟩ := hx
        obtain ⟨c₂, hc₂⟩ := hy
        refine ⟨c₁ + c₂, ?_⟩
        rw [map_add, map_add]
        conv_lhs => rw [hc₁, hc₂]
        abel
    | tmul c ω =>
        have hsub : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        exact Submodule.span_induction
          (p := fun ω _ => ∃ c' : I.Cotangent, c ⊗ₜ[B] ω =
            firstOrderConormalDiffLinear (k := k) I c' + P'' (c ⊗ₜ[B] ω))
          (fun x hx => by
            obtain ⟨b, rfl⟩ := hx
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            obtain ⟨c', hc'⟩ := hStep r b
            refine ⟨c', ?_⟩
            have e1 : (Ideal.Quotient.mk I r) ⊗ₜ[B] KaehlerDifferential.D k B b =
                ((r • (1 : B ⧸ I)) ⊗ₜ[B] KaehlerDifferential.D k B b) := by
              congr 1
              rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
            rw [e1]
            exact hc')
          (by
            refine ⟨0, ?_⟩
            rw [TensorProduct.tmul_zero, map_zero, map_zero, add_zero])
          (fun x y _ _ ihx ihy => by
            obtain ⟨c₁, hc₁⟩ := ihx
            obtain ⟨c₂, hc₂⟩ := ihy
            refine ⟨c₁ + c₂, ?_⟩
            rw [TensorProduct.tmul_add, map_add, map_add]
            conv_lhs => rw [hc₁, hc₂]
            abel)
          (fun s ω _ ih => by
            obtain ⟨c', hc'⟩ := ih
            refine ⟨s • c', ?_⟩
            rw [TensorProduct.tmul_smul s c ω,
              map_smul (firstOrderConormalDiffLinear (k := k) I) s c']
            conv_lhs => rw [hc', smul_add]
            congr 1
            exact (map_smul P'' (algebraMap B (B ⧸ I) s) (c ⊗ₜ[B] ω)).symm)
          hsub
  obtain ⟨c, hc⟩ := hInd u
  rw [hu, add_zero] at hc
  exact ⟨c, hc.symm⟩

end FirstOrderConormalBridgeApi

end HodgeAtoms
