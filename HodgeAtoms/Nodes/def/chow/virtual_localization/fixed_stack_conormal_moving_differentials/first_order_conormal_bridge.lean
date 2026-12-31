module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.comodule_conormal_diff
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Kaehler.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

section FirstOrderConormalBridge

universe u
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] (I : Ideal B)
variable {Λ : Type u} [AddCommGroup Λ] [DecidableEq Λ]

/-- Scalar action of `B ⧸ I ^ 2` on `B ⧸ I`, via the quotient map `B ⧸ I ^ 2 →+* B ⧸ I`.
(The conclusion does not mention `k`, so instance resolution never has to guess `k`.) -/
local instance firstOrderAlgebraQuotient : Algebra (B ⧸ I ^ 2) (B ⧸ I) :=
  (Ideal.quotientMap I (RingHom.id B)
    ((Ideal.pow_le_self (show 2 ≠ 0 by norm_num)).trans_eq (Ideal.comap_id I).symm)).toAlgebra

def firstOrderIdeal : Ideal (B ⧸ I ^ 2) :=
  I.map (Ideal.Quotient.mk (I ^ 2))

theorem firstOrderIdeal_sq_eq_bot : (firstOrderIdeal I) ^ 2 = ⊥ := by
  rw [firstOrderIdeal, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

theorem ker_algebraMap_firstOrderAlgebraQuotient :
    RingHom.ker (algebraMap (B ⧸ I ^ 2) (B ⧸ I)) = firstOrderIdeal I := by
  ext x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I ^ 2) x
  have hmk : algebraMap (B ⧸ I ^ 2) (B ⧸ I) (Ideal.Quotient.mk (I ^ 2) b) =
      Ideal.Quotient.mk I b := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk, RingHom.id_apply]
  rw [RingHom.mem_ker, hmk, Ideal.Quotient.eq_zero_iff_mem, firstOrderIdeal]
  constructor
  · intro hb
    exact Ideal.mem_map_of_mem _ hb
  · intro hb
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hb
    obtain ⟨c, hcI, hcb⟩ := hb
    have hdiff : b - c ∈ I ^ 2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hcb, sub_self]
    have hdiffI : b - c ∈ I := Ideal.pow_le_self (by norm_num : 2 ≠ 0) hdiff
    simpa using I.add_mem hdiffI hcI

local instance firstOrderBModule :
    Module B ((B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k]) :=
  Module.compHom _ (algebraMap B (B ⧸ I ^ 2))

local instance firstOrderSMulCommClass :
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

def firstOrderKaehlerMapTo : Ω[B⁄k] →ₗ[B] (B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k] where
  toFun ω := (1 : B ⧸ I) ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω
  map_add' ω₁ ω₂ := by simp [TensorProduct.tmul_add, map_add]
  map_smul' b ω := by
    haveI : IsScalarTower B (B ⧸ I ^ 2) (B ⧸ I) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        rw [RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, RingHom.id_apply]
    show (1 : B ⧸ I) ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) (b • ω) =
      algebraMap B (B ⧸ I ^ 2) b • (1 ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω)
    rw [map_smul (KaehlerDifferential.map k k B (B ⧸ I ^ 2)) b ω,
      TensorProduct.tmul_smul b (1 : B ⧸ I) _,
      TensorProduct.smul_tmul' (algebraMap B (B ⧸ I ^ 2) b) (1 : B ⧸ I)]
    rfl


/-- The B-linear map `B ⧸ I →ₗ[B] Ω[B⁄k] →ₗ[B] (B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k]`
sending `a, ω ↦ a ⊗ₜₗ KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω`. -/
def firstOrderKaehlerLiftForm : (B ⧸ I) →ₗ[B] (Ω[B⁄k] →ₗ[B] (B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k]) where
  toFun a :=
    { toFun := fun ω => a ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω
      map_add' := fun ω₁ ω₂ => by
        simp [TensorProduct.tmul_add, map_add]
      map_smul' := fun b ω => by
        haveI : IsScalarTower B (B ⧸ I ^ 2) (B ⧸ I) :=
          IsScalarTower.of_algebraMap_eq fun x => by
            rw [RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq,
              Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, RingHom.id_apply]
        show a ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) (b • ω) =
          algebraMap B (B ⧸ I ^ 2) b • (a ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω)
        rw [map_smul (KaehlerDifferential.map k k B (B ⧸ I ^ 2)) b ω,
          TensorProduct.tmul_smul b a _,
          TensorProduct.smul_tmul' (algebraMap B (B ⧸ I ^ 2) b) a]
        rfl }
  map_add' := fun a₁ a₂ => by
    ext ω
    show (a₁ + a₂) ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω =
      a₁ ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω +
        a₂ ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω
    rw [TensorProduct.add_tmul]
  map_smul' := fun c a => by
    haveI : IsScalarTower B (B ⧸ I ^ 2) (B ⧸ I) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        rw [RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, RingHom.id_apply]
    ext ω
    show (c • a) ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω =
      algebraMap B (B ⧸ I ^ 2) c • (a ⊗ₜ[B ⧸ I ^ 2] KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω)
    rw [TensorProduct.smul_tmul' (algebraMap B (B ⧸ I ^ 2) c) a _]
    rfl

/-- The B-linear map `(B ⧸ I) ⊗[B] Ω[B⁄k] →ₗ[B] (B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k]`,
sending `a ⊗ₜ ω ↦ a ⊗ₜₗ KaehlerDifferential.map k k B (B ⧸ I ^ 2) ω`. -/
def firstOrderPullbackKaehlerTo :
    (B ⧸ I) ⊗[B] Ω[B⁄k] →ₗ[B] (B ⧸ I) ⊗[B ⧸ I ^ 2] Ω[(B ⧸ I ^ 2)⁄k] :=
  TensorProduct.lift (R := B) (firstOrderKaehlerLiftForm (k := k) I)



/-- The `k`-linear map underlying `b ↦ 1 ⊗ₜ D k B b`. -/
def firstOrderDToTensorUnit : B →ₗ[k] (B ⧸ I) ⊗[B] Ω[B⁄k] where
  toFun b := (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b
  map_add' a b := by simp [map_add, TensorProduct.tmul_add]
  map_smul' c a := by
    rw [Derivation.map_smul (KaehlerDifferential.D k B) c a,
      TensorProduct.tmul_smul c (1 : B ⧸ I) _, RingHom.id_apply]

theorem tmul_one_D_eq_zero_of_mem_sq {z : B} (hz : z ∈ I ^ 2) :
    (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B z = 0 := by
  have key : (I ^ 2).restrictScalars k ≤ LinearMap.ker (firstOrderDToTensorUnit (k := k) I) := by
    have key' : I.restrictScalars k * I.restrictScalars k ≤
        LinearMap.ker (firstOrderDToTensorUnit (k := k) I) := by
      rw [Submodule.mul_le]
      intro x hx y hy
      rw [LinearMap.mem_ker]
      have e1 : algebraMap B (B ⧸ I) x = 0 := by
        rw [Ideal.Quotient.algebraMap_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have e2 : algebraMap B (B ⧸ I) y = 0 := by
        rw [Ideal.Quotient.algebraMap_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
      show (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (x * y) = 0
      rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul (R := B),
        TensorProduct.tmul_smul (R := B), TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, e1, e2,
        TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
    rw [pow_two, Ideal.restrictScalars_mul]
    exact key'
  exact key hz

/-- The algebraic conormal map `I.Cotangent →ₗ[B] (B ⧸ I) ⊗[B] Ω[B⁄k]`, sending `[y]` to
`1 ⊗ₜ D k B y`. -/
def firstOrderConormalMap : I.Cotangent →ₗ[B] (B ⧸ I) ⊗[B] KaehlerDifferential k B where
  toFun x :=
    x.liftOn (fun y => (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (y : B)) (by
      intro y₁ y₂ h
      have h2 : I.toCotangent y₁ = I.toCotangent y₂ := Quotient.sound h
      have hdiff : ((y₁ : B) - (y₂ : B)) ∈ I ^ 2 :=
        (Ideal.toCotangent_eq (I := I) (x := y₁) (y := y₂)).mp h2
      have h0 := tmul_one_D_eq_zero_of_mem_sq (k := k) I hdiff
      rw [map_sub, TensorProduct.tmul_sub, sub_eq_zero] at h0
      exact h0)
  map_add' x y := by
    obtain ⟨x', rfl⟩ := Ideal.toCotangent_surjective I x
    obtain ⟨y', rfl⟩ := Ideal.toCotangent_surjective I y
    show (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B ((x' : B) + (y' : B)) =
      (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (x' : B) +
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (y' : B)
    rw [map_add, TensorProduct.tmul_add]
  map_smul' c x := by
    obtain ⟨x', rfl⟩ := Ideal.toCotangent_surjective I x
    have hxsmul : (x' : B) • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B c) = 0 := by
      rw [show (x' : B) • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B c) =
          ((x' : B) • (1 : B ⧸ I)) ⊗ₜ[B] KaehlerDifferential.D k B c from rfl,
        show (x' : B) • (1 : B ⧸ I) = 0 from by
          rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
            Ideal.Quotient.eq_zero_iff_mem.mpr x'.2],
        TensorProduct.zero_tmul]
    show (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B ((c • x') : I).1 =
      c • ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B ((x' : I) : B))
    rw [show ((c • x') : I).1 = c * (x' : B) from rfl, Derivation.leibniz,
      TensorProduct.tmul_add, TensorProduct.tmul_smul c (1 : B ⧸ I) _,
      TensorProduct.tmul_smul (x' : B) (1 : B ⧸ I) _, hxsmul, add_zero]


/-- Alias matching the affine consumer's name. -/
abbrev firstOrderConormalDiffLinear (I : Ideal B) :
    I.Cotangent →ₗ[B] (B ⧸ I) ⊗[B] KaehlerDifferential k B :=
  firstOrderConormalMap (k := k) I



/-- If `mk (I ^ 2) b₀ = weightProj 1 (mk (I ^ 2) b)`, then `b - b₀ ∈ I`. -/
theorem sub_mem_of_mk_eq_weightProj_one
    [TauCeti.ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I)
    {b b₀ : B}
    (hb₀ : Ideal.Quotient.mk (I ^ 2) b₀ =
      TauCeti.Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) 1
        (Ideal.Quotient.mk (I ^ 2) b)) :
    b - b₀ ∈ I := by
  rw [← movingIdeal_comoduleWeightSubmodule_eq_fixedPointIdeal (k := k)
    (B := B ⧸ I ^ 2) (Λ := Λ)] at hI
  have hz : Ideal.Quotient.mk (I ^ 2) b - Ideal.Quotient.mk (I ^ 2) b₀ ∈
      movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) := by
    rw [movingIdeal_comoduleWeightSubmodule_eq_fixedPointIdeal (k := k)
      (B := B ⧸ I ^ 2) (Λ := Λ)]
    exact hb₀ ▸ TauCeti.Comodule.sub_weightProj_one_mem_fixedPointIdeal
      (Ideal.Quotient.mk (I ^ 2) b)
  rw [hI, firstOrderIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
  obtain ⟨c, hcI, hcb⟩ := hz
  have hq : b - b₀ - c ∈ I ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, ← hcb]
    exact sub_self _
  have hqI : b - b₀ - c ∈ I := Ideal.pow_le_self (by norm_num) hq
  have : b - b₀ = c + (b - b₀ - c) := by abel
  rw [this]
  exact I.add_mem hcI hqI

theorem firstOrder_tmul_D_sub_weightProj_one_mem_range_of_comodule
    [TauCeti.ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I)
    (b b₀ : B)
    (hb₀ : Ideal.Quotient.mk (I ^ 2) b₀ =
      TauCeti.Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) 1
        (Ideal.Quotient.mk (I ^ 2) b)) :
    ∃ y : I,
      (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (y : B) =
        (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b -
          (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B b₀ := by
  have hxy : b - b₀ ∈ I := sub_mem_of_mk_eq_weightProj_one (k := k) (B := B) (I := I)
    (Λ := Λ) hI hb₀
  refine ⟨⟨b - b₀, hxy⟩, ?_⟩
  show (1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D k B (b - b₀) = _
  rw [map_sub, TensorProduct.tmul_sub]



/-- If `B ⧸ I ^ 2` carries a split-torus comodule structure whose fixed-point ideal is
`firstOrderIdeal I`, then the weight-zero projector on `I` vanishes. -/
theorem firstOrder_weightZero_eq_zero_of_comodule
    [TauCeti.ComoduleAlgebra k (MonoidAlgebra k (Multiplicative Λ)) (B ⧸ I ^ 2)]
    (hI : TauCeti.Comodule.fixedPointIdeal k (Multiplicative Λ) (B ⧸ I ^ 2) = firstOrderIdeal I)
    {x : B} (hx : x ∈ I) :
    TauCeti.Comodule.weightProj k (Multiplicative Λ) (B ⧸ I ^ 2) 1
      (Ideal.Quotient.mk (I ^ 2) x) = 0 := by
  letI := comoduleWeightSubmodule_gradedAlgebra (k := k) (Λ := Λ) (B := B ⧸ I ^ 2)
  rw [← movingIdeal_comoduleWeightSubmodule_eq_fixedPointIdeal (k := k)
    (B := B ⧸ I ^ 2) (Λ := Λ)] at hI
  -- hI : movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) = firstOrderIdeal I
  set z := Ideal.Quotient.mk (I ^ 2) x with hz_def
  have hz_mov : z ∈ movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) := by
    rw [hI]
    exact Ideal.mem_map_of_mem _ hx
  have hwd := sub_decompose_zero_mem_movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) z
  have hdecomp :
      (DirectSum.decompose (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) z (0 : Λ) :
        B ⧸ I ^ 2) ∈ comoduleWeightSubmodule k Λ (B ⧸ I ^ 2) 0 :=
    (DirectSum.decompose (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) z (0 : Λ)).2
  have hw_mov :
      (DirectSum.decompose (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) z (0 : Λ) :
        B ⧸ I ^ 2) ∈ movingIdeal (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) := by
    have hsub : (DirectSum.decompose (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) z (0 : Λ) :
        B ⧸ I ^ 2) = z - (z - (DirectSum.decompose
          (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2)) z (0 : Λ) : B ⧸ I ^ 2)) := by abel
    rw [hsub]
    exact Ideal.sub_mem _ hz_mov hwd
  have hw_sq := movingIdeal_weightZero_le_sq (comoduleWeightSubmodule k Λ (B ⧸ I ^ 2))
    hw_mov hdecomp
  rw [hI, firstOrderIdeal_sq_eq_bot, Ideal.mem_bot] at hw_sq
  rw [← weightZeroProj_comoduleWeightSubmodule_eq (k := k) (Λ := Λ) (B := B ⧸ I ^ 2) z]
  exact hw_sq

end FirstOrderConormalBridge

end HodgeAtoms
