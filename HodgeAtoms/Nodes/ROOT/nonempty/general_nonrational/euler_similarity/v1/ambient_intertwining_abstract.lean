module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.tensor_prod_pi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.equivariance_bridge

public section

open scoped TensorProduct BigOperators Matrix Classical

namespace HodgeAtoms

/-- Abstract ambient Euler intertwining over a commutative ring `S`: given a `T`-linear
isomorphism `Ψ` between `V₀ ⊗ ℂ T` and `(V₁ ⊗ ℂ T) × (Fin m → V₂ ⊗ ℂ T)` commuting with
two derivations `D₁, D₂` that kill `1`, `T`-linear endomorphisms `E₀, E₁, E₂ k` intertwined
by `Ψ` modulo left multiples of `z`, and a `ℂ`-linear map `p : T →ₗ[ℂ] S` satisfying
`p 1 = 1`, `p (z * _) = 0`, and the conditional product rule on `Good = ker D₁ ∩ ker D₂`,
the projected matrices `P.map p, Q.map p` are mutually inverse over `S`, intertwine
`K₀.map p` with the block-diagonal ambient matrix `KW.map p`, and all entries of `P` and `Q`
are `Good`. -/
theorem ambientEulerIntertwining_abstract
    {T S V₀ V₁ V₂ I₀ I₁ I₂ : Type}
    [Ring T] [Algebra ℂ T] [CommRing S] [Module ℂ S]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {m : ℕ}
    (b₀ : Module.Basis I₀ ℂ V₀) (b₁ : Module.Basis I₁ ℂ V₁) (b₂ : Module.Basis I₂ ℂ V₂)
    (Ψ : V₀ ⊗[ℂ] T ≃ₗ[ℂ] (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T))
    (hΨ : ∀ (f : T) (y : V₀ ⊗[ℂ] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (E₀ : T ⊗[ℂ] V₀ →ₗ[T] T ⊗[ℂ] V₀)
    (E₁ : T ⊗[ℂ] V₁ →ₗ[T] T ⊗[ℂ] V₁)
    (E₂ : Fin m → (T ⊗[ℂ] V₂ →ₗ[T] T ⊗[ℂ] V₂))
    (z : T) (p : T →ₗ[ℂ] S) (hp_one : p 1 = 1) (hp_z : ∀ x : T, p (z * x) = 0)
    (Good : T → Prop)
    (hp_mul : ∀ x y : T, Good x ∨ Good y → p (x * y) = p x * p y)
    (D₁ D₂ : T →ₗ[ℂ] T) (hD_one : D₁ 1 = 0 ∧ D₂ 1 = 0)
    (hGood_iff : ∀ x : T, Good x ↔ D₁ x = 0 ∧ D₂ x = 0)
    (hD_comm : ∀ D ∈ ({D₁, D₂} : Set (T →ₗ[ℂ] T)), ∀ y : V₀ ⊗[ℂ] T,
      Ψ (LinearMap.lTensor _ D y) =
        (LinearMap.lTensor _ D (Ψ y).1, fun j => LinearMap.lTensor _ D ((Ψ y).2 j)))
    (hInter : ∀ j : I₀, ∃ (r₀ : T ⊗[ℂ] V₀) (r₁ : T ⊗[ℂ] V₁) (r₂ : Fin m → T ⊗[ℂ] V₂),
      (TensorProduct.comm ℂ V₁ T
          (Ψ (TensorProduct.comm ℂ T V₀ (z • r₀ - E₀ (b₀.baseChange T j)))).1,
        fun k => TensorProduct.comm ℂ V₂ T
          ((Ψ (TensorProduct.comm ℂ T V₀ (z • r₀ - E₀ (b₀.baseChange T j)))).2 k)) =
      (z • r₁ - E₁ (TensorProduct.comm ℂ V₁ T (Ψ (b₀ j ⊗ₜ[ℂ] 1)).1),
        fun k => z • r₂ k - E₂ k (TensorProduct.comm ℂ V₂ T ((Ψ (b₀ j ⊗ₜ[ℂ] 1)).2 k)))) :
    let W' := V₁ × (Fin m → V₂)
    let bW : Module.Basis (I₁ ⊕ Σ _ : Fin m, I₂) ℂ W' := b₁.prod (Pi.basis fun _ : Fin m => b₂)
    let distA := tensorProdPiEquiv T V₁ V₂ m
    let E_W : T ⊗[ℂ] W' →ₗ[T] T ⊗[ℂ] W' :=
      distA.symm.toLinearMap ∘ₗ
        (E₁.prodMap (LinearMap.pi fun j => (E₂ j).comp (LinearMap.proj j))) ∘ₗ
        distA.toLinearMap
    let eCod : ((V₁ ⊗[ℂ] T) × (Fin m → (V₂ ⊗[ℂ] T))) ≃ₗ[ℂ] (T ⊗[ℂ] W') :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ V₁ T)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ V₂ T)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ T (fun _ : Fin m => V₂)).symm)).trans
        (TensorProduct.prodRight ℂ ℂ T V₁ (Fin m → V₂)).symm
    let ΨC : T ⊗[ℂ] V₀ ≃ₗ[ℂ] T ⊗[ℂ] W' := ((TensorProduct.comm ℂ T V₀).trans Ψ).trans eCod
    let P : Matrix (I₁ ⊕ Σ _ : Fin m, I₂) I₀ T :=
      fun i j => (bW.baseChange T).repr (ΨC (b₀.baseChange T j)) i
    let Q : Matrix I₀ (I₁ ⊕ Σ _ : Fin m, I₂) T :=
      fun i j => (b₀.baseChange T).repr (ΨC.symm (bW.baseChange T j)) i
    let K₀ : Matrix I₀ I₀ T := fun i j => (b₀.baseChange T).repr (E₀ (b₀.baseChange T j)) i
    let K₁ : Matrix I₁ I₁ T := fun i j => (b₁.baseChange T).repr (E₁ (b₁.baseChange T j)) i
    let K₂ : Fin m → Matrix I₂ I₂ T :=
      fun k i j => (b₂.baseChange T).repr (E₂ k (b₂.baseChange T j)) i
    let KW : Matrix (I₁ ⊕ Σ _ : Fin m, I₂) (I₁ ⊕ Σ _ : Fin m, I₂) T :=
      fun i j => (bW.baseChange T).repr (E_W (bW.baseChange T j)) i
    (∀ i j, Good (P i j)) ∧ (∀ i j, Good (Q i j)) ∧
    Q.map p * P.map p = 1 ∧ P.map p * Q.map p = 1 ∧
    P.map p * K₀.map p = KW.map p * P.map p ∧
    (∀ i₁ j₁, KW.map p (Sum.inl i₁) (Sum.inl j₁) = K₁.map p i₁ j₁) ∧
    (∀ i₁ j₂, KW.map p (Sum.inl i₁) (Sum.inr j₂) = 0) ∧
    (∀ i₂ j₁, KW.map p (Sum.inr i₂) (Sum.inl j₁) = 0) ∧
    (∀ k k' i₂ j₂, KW.map p (Sum.inr ⟨k', i₂⟩) (Sum.inr ⟨k, j₂⟩) =
      if k' = k then (K₂ k).map p i₂ j₂ else 0) := by
  intro W' bW distA E_W eCod ΨC P Q K₀ K₁ K₂ KW
  obtain ⟨ΨA, hΨA, -⟩ := hodgeWeightRestriction_equivarianceBridge b₀ b₁ b₂ Ψ hΨ
  have hΨA_symm : ∀ y : T ⊗[ℂ] W', ΨA.symm y = ΨC.symm y := by
    intro y
    apply ΨC.injective
    rw [ΨC.apply_symm_apply, ← hΨA, ΨA.apply_symm_apply]
  have hrTensor_coord : ∀ {V I : Type} [AddCommGroup V] [Module ℂ V]
      (c : Module.Basis I ℂ V) (u : T →ₗ[ℂ] T) (x : T ⊗[ℂ] V) (i : I),
      (c.baseChange T).repr (LinearMap.rTensor V u x) i = u ((c.baseChange T).repr x i) := by
    intro V I _ _ c u x i
    induction x using TensorProduct.inductionOn with
    | tmul t v =>
      rw [LinearMap.rTensor_tmul, Module.Basis.baseChange_repr_tmul,
        Module.Basis.baseChange_repr_tmul, map_smul]
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
  have heCod_symm_tmul : ∀ (t : T) (v₁ : V₁) (f : Fin m → V₂),
      eCod.symm (t ⊗ₜ[ℂ] (v₁, f)) = (v₁ ⊗ₜ[ℂ] t, fun j => f j ⊗ₜ[ℂ] t) := fun _ _ _ => rfl
  have hdistA_eCod : ∀ u : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T),
      distA (eCod u) = (TensorProduct.comm ℂ V₁ T u.1, fun j => TensorProduct.comm ℂ V₂ T (u.2 j)) := by
    intro u
    obtain ⟨y, rfl⟩ := eCod.symm.surjective u
    rw [eCod.apply_symm_apply]
    induction y using TensorProduct.inductionOn with
    | tmul t w =>
      obtain ⟨v₁, f⟩ := w
      rw [tensorProdPiEquiv_tmul, heCod_symm_tmul]
      rfl
    | add x y hx hy =>
      rw [map_add, hx, hy, map_add]
      exact Prod.ext (by simp) (funext fun j => by simp)
  have heCod_rTensor : ∀ (u : T →ₗ[ℂ] T) (w : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T)),
      eCod (LinearMap.lTensor V₁ u w.1, fun j => LinearMap.lTensor V₂ u (w.2 j)) =
        LinearMap.rTensor W' u (eCod w) := by
    intro u w
    apply eCod.symm.injective
    rw [eCod.symm_apply_apply]
    obtain ⟨y, rfl⟩ := eCod.symm.surjective w
    rw [eCod.apply_symm_apply]
    induction y using TensorProduct.inductionOn with
    | tmul t z' =>
      obtain ⟨v₁, f⟩ := z'
      rw [LinearMap.rTensor_tmul, heCod_symm_tmul, heCod_symm_tmul]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, ← hx, ← hy]
      exact Prod.ext (by simp) (funext fun j => by simp)
  have hΨC_rTensor : ∀ D ∈ ({D₁, D₂} : Set (T →ₗ[ℂ] T)), ∀ y : T ⊗[ℂ] V₀,
      ΨC (LinearMap.rTensor V₀ D y) = LinearMap.rTensor W' D (ΨC y) := by
    intro D hD y
    have hcomm_rTensor : TensorProduct.comm ℂ T V₀ (LinearMap.rTensor V₀ D y) =
        LinearMap.lTensor V₀ D (TensorProduct.comm ℂ T V₀ y) := by
      induction y using TensorProduct.inductionOn with
      | tmul t v => rfl
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
    change eCod (Ψ (TensorProduct.comm ℂ T V₀ (LinearMap.rTensor V₀ D y))) =
      LinearMap.rTensor W' D (eCod (Ψ (TensorProduct.comm ℂ T V₀ y)))
    rw [hcomm_rTensor, hD_comm D hD, heCod_rTensor]
  have hΨC_symm_rTensor : ∀ D ∈ ({D₁, D₂} : Set (T →ₗ[ℂ] T)), ∀ y : T ⊗[ℂ] W',
      ΨC.symm (LinearMap.rTensor W' D y) = LinearMap.rTensor V₀ D (ΨC.symm y) := by
    intro D hD y
    apply ΨC.injective
    rw [ΨC.apply_symm_apply, hΨC_rTensor D hD, ΨC.apply_symm_apply]
  have hGoodP : ∀ i j, Good (P i j) := by
    intro i j
    rw [hGood_iff]
    constructor
    · change D₁ ((bW.baseChange T).repr (ΨC (b₀.baseChange T j)) i) = 0
      rw [← hrTensor_coord bW D₁ (ΨC (b₀.baseChange T j)) i,
        ← hΨC_rTensor D₁ (Set.mem_insert _ _)]
      have h0 : LinearMap.rTensor V₀ D₁ (b₀.baseChange T j) = 0 := by
        rw [Module.Basis.baseChange_apply, LinearMap.rTensor_tmul, hD_one.1, TensorProduct.zero_tmul]
      rw [h0, map_zero, map_zero, Finsupp.zero_apply]
    · change D₂ ((bW.baseChange T).repr (ΨC (b₀.baseChange T j)) i) = 0
      rw [← hrTensor_coord bW D₂ (ΨC (b₀.baseChange T j)) i,
        ← hΨC_rTensor D₂ (Set.mem_insert_of_mem _ rfl)]
      have h0 : LinearMap.rTensor V₀ D₂ (b₀.baseChange T j) = 0 := by
        rw [Module.Basis.baseChange_apply, LinearMap.rTensor_tmul, hD_one.2, TensorProduct.zero_tmul]
      rw [h0, map_zero, map_zero, Finsupp.zero_apply]
  have hGoodQ : ∀ i j, Good (Q i j) := by
    intro i j
    rw [hGood_iff]
    constructor
    · change D₁ ((b₀.baseChange T).repr (ΨC.symm (bW.baseChange T j)) i) = 0
      rw [← hrTensor_coord b₀ D₁ (ΨC.symm (bW.baseChange T j)) i,
        ← hΨC_symm_rTensor D₁ (Set.mem_insert _ _)]
      have h0 : LinearMap.rTensor W' D₁ (bW.baseChange T j) = 0 := by
        rw [Module.Basis.baseChange_apply, LinearMap.rTensor_tmul, hD_one.1, TensorProduct.zero_tmul]
      rw [h0, map_zero, map_zero, Finsupp.zero_apply]
    · change D₂ ((b₀.baseChange T).repr (ΨC.symm (bW.baseChange T j)) i) = 0
      rw [← hrTensor_coord b₀ D₂ (ΨC.symm (bW.baseChange T j)) i,
        ← hΨC_symm_rTensor D₂ (Set.mem_insert_of_mem _ rfl)]
      have h0 : LinearMap.rTensor W' D₂ (bW.baseChange T j) = 0 := by
        rw [Module.Basis.baseChange_apply, LinearMap.rTensor_tmul, hD_one.2, TensorProduct.zero_tmul]
      rw [h0, map_zero, map_zero, Finsupp.zero_apply]
  have hmat_comp : ∀ {U₁ U₂ U₃ J₁ J₂ J₃ : Type}
      [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂] [AddCommGroup U₃] [Module ℂ U₃]
      [Fintype J₂] [DecidableEq J₂]
      (c₁ : Module.Basis J₁ ℂ U₁) (c₂ : Module.Basis J₂ ℂ U₂) (c₃ : Module.Basis J₃ ℂ U₃)
      (F : T ⊗[ℂ] U₁ →ₗ[T] T ⊗[ℂ] U₂) (G : T ⊗[ℂ] U₂ →ₗ[T] T ⊗[ℂ] U₃) (i : J₃) (j : J₁),
      (c₃.baseChange T).repr (G (F (c₁.baseChange T j))) i =
        ∑ k : J₂, (c₂.baseChange T).repr (F (c₁.baseChange T j)) k *
          (c₃.baseChange T).repr (G (c₂.baseChange T k)) i := by
    intro U₁ U₂ U₃ J₁ J₂ J₃ _ _ _ _ _ _ _ _ c₁ c₂ c₃ F G i j
    conv_lhs => rw [← (c₂.baseChange T).sum_repr (F (c₁.baseChange T j))]
    change (c₃.baseChange T).coord i (G (∑ k : J₂, _)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hQP : Q.map p * P.map p = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hid : ∑ k, P k j * Q i k = if i = j then 1 else 0 := by
      have hc := hmat_comp b₀ bW b₀ ΨA.toLinearMap ΨA.symm.toLinearMap i j
      simp only [LinearEquiv.coe_toLinearMap, hΨA, hΨA_symm] at hc
      have hself : (b₀.baseChange T).repr (ΨC.symm (ΨC (b₀.baseChange T j))) i =
          if i = j then 1 else 0 := by
        rw [ΨC.symm_apply_apply, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
      rw [hself] at hc
      exact hc.symm
    calc
      ∑ k, (Q.map p) i k * (P.map p) k j
          = ∑ k, p (P k j) * p (Q i k) :=
        Finset.sum_congr rfl fun k _ => mul_comm (p (Q i k)) (p (P k j))
      _ = ∑ k, p (P k j * Q i k) :=
        Finset.sum_congr rfl fun k _ => (hp_mul (P k j) (Q i k) (Or.inl (hGoodP k j))).symm
      _ = p (∑ k, P k j * Q i k) := (map_sum p _ _).symm
      _ = p (if i = j then 1 else 0) := by rw [hid]
      _ = if i = j then 1 else 0 := by split_ifs <;> simp [hp_one]
  have hPQ : P.map p * Q.map p = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hid : ∑ k, Q k j * P i k = if i = j then 1 else 0 := by
      have hc := hmat_comp bW b₀ bW ΨA.symm.toLinearMap ΨA.toLinearMap i j
      simp only [LinearEquiv.coe_toLinearMap, hΨA, hΨA_symm] at hc
      have hself : (bW.baseChange T).repr (ΨC (ΨC.symm (bW.baseChange T j))) i =
          if i = j then 1 else 0 := by
        rw [ΨC.apply_symm_apply, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
      rw [hself] at hc
      exact hc.symm
    calc
      ∑ k, (P.map p) i k * (Q.map p) k j
          = ∑ k, p (Q k j) * p (P i k) :=
        Finset.sum_congr rfl fun k _ => mul_comm (p (P i k)) (p (Q k j))
      _ = ∑ k, p (Q k j * P i k) :=
        Finset.sum_congr rfl fun k _ => (hp_mul (Q k j) (P i k) (Or.inl (hGoodQ k j))).symm
      _ = p (∑ k, Q k j * P i k) := (map_sum p _ _).symm
      _ = p (if i = j then 1 else 0) := by rw [hid]
      _ = if i = j then 1 else 0 := by split_ifs <;> simp [hp_one]
  have hPK : P.map p * K₀.map p = KW.map p * P.map p := by
    ext i j
    obtain ⟨r₀, r₁, r₂, hEq⟩ := hInter j
    have hdiff_W : ΨA (E₀ (b₀.baseChange T j)) - E_W (ΨA (b₀.baseChange T j)) =
        z • (ΨA r₀ - distA.symm (r₁, r₂)) := by
      apply distA.injective
      rw [map_sub, map_smul, map_sub, distA.apply_symm_apply]
      have hLHS_dist : distA (ΨA (z • r₀ - E₀ (b₀.baseChange T j))) =
          (TensorProduct.comm ℂ V₁ T
              (Ψ (TensorProduct.comm ℂ T V₀ (z • r₀ - E₀ (b₀.baseChange T j)))).1,
            fun k => TensorProduct.comm ℂ V₂ T
              ((Ψ (TensorProduct.comm ℂ T V₀ (z • r₀ - E₀ (b₀.baseChange T j)))).2 k)) := by
        rw [hΨA]
        exact hdistA_eCod _
      have hEW_dist : distA (E_W (ΨA (b₀.baseChange T j))) =
          (E₁ (TensorProduct.comm ℂ V₁ T (Ψ (b₀ j ⊗ₜ[ℂ] 1)).1),
            fun k => E₂ k (TensorProduct.comm ℂ V₂ T ((Ψ (b₀ j ⊗ₜ[ℂ] 1)).2 k))) := by
        change distA (distA.symm ((E₁.prodMap (LinearMap.pi fun k => (E₂ k).comp (LinearMap.proj k)))
          (distA (ΨA (b₀.baseChange T j))))) = _
        rw [distA.apply_symm_apply, hΨA]
        have hb0 : TensorProduct.comm ℂ T V₀ (b₀.baseChange T j) = b₀ j ⊗ₜ[ℂ] (1 : T) := by
          rw [Module.Basis.baseChange_apply]; rfl
        change (E₁ (distA (eCod (Ψ (TensorProduct.comm ℂ T V₀ (b₀.baseChange T j))))).1,
          fun k => E₂ k ((distA (eCod (Ψ (TensorProduct.comm ℂ T V₀ (b₀.baseChange T j))))).2 k)) = _
        rw [hdistA_eCod, hb0]
      rw [map_sub, map_smul, map_sub, map_smul] at hLHS_dist
      have hcomb : z • distA (ΨA r₀) - distA (ΨA (E₀ (b₀.baseChange T j))) =
          z • (r₁, r₂) - distA (E_W (ΨA (b₀.baseChange T j))) := by
        rw [hLHS_dist, hEq, hEW_dist]
        ext
        · simp
        · simp
      have hneg := congrArg Neg.neg hcomb
      simp only [neg_sub] at hneg
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hneg
    have hcoord := congrArg (fun y => (bW.baseChange T).coord i y) hdiff_W
    rw [map_sub, map_smul, smul_eq_mul] at hcoord
    have hp_diff := congrArg p hcoord
    rw [map_sub, hp_z] at hp_diff
    have hp_eq : p ((bW.baseChange T).repr (ΨA (E₀ (b₀.baseChange T j))) i) =
        p ((bW.baseChange T).repr (E_W (ΨA (b₀.baseChange T j))) i) :=
      sub_eq_zero.mp hp_diff
    have hL_mat := hmat_comp b₀ b₀ bW E₀ ΨA.toLinearMap i j
    have hR_mat := hmat_comp b₀ bW bW ΨA.toLinearMap E_W i j
    simp only [LinearEquiv.coe_toLinearMap, hΨA] at hL_mat hR_mat
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc
      ∑ k, (P.map p) i k * (K₀.map p) k j
          = ∑ k, p (K₀ k j) * p (P i k) :=
        Finset.sum_congr rfl fun k _ => mul_comm (p (P i k)) (p (K₀ k j))
      _ = ∑ k, p (K₀ k j * P i k) :=
        Finset.sum_congr rfl fun k _ => (hp_mul (K₀ k j) (P i k) (Or.inr (hGoodP i k))).symm
      _ = p (∑ k, K₀ k j * P i k) := (map_sum p _ _).symm
      _ = p ((bW.baseChange T).repr (ΨA (E₀ (b₀.baseChange T j))) i) := by
        rw [← hL_mat, hΨA]
      _ = p ((bW.baseChange T).repr (E_W (ΨA (b₀.baseChange T j))) i) := hp_eq
      _ = p (∑ k, P k j * KW i k) := by rw [hΨA, hR_mat]
      _ = ∑ k, p (P k j * KW i k) := map_sum p _ _
      _ = ∑ k, p (P k j) * p (KW i k) :=
        Finset.sum_congr rfl fun k _ => hp_mul (P k j) (KW i k) (Or.inl (hGoodP k j))
      _ = ∑ k, (KW.map p) i k * (P.map p) k j :=
        Finset.sum_congr rfl fun k _ => mul_comm (p (P k j)) (p (KW i k))
  have hEW_inl : ∀ (j₁ : I₁),
      E_W (bW.baseChange T (Sum.inl j₁)) =
        distA.symm (E₁ (b₁.baseChange T j₁), 0) := by
    intro j₁
    change distA.symm ((E₁.prodMap (LinearMap.pi fun k => (E₂ k).comp (LinearMap.proj k)))
      (distA (bW.baseChange T (Sum.inl j₁)))) = _
    congr 1
    have hbw : bW.baseChange T (Sum.inl j₁) = (1 : T) ⊗ₜ[ℂ] (b₁ j₁, 0) := by
      rw [Module.Basis.baseChange_apply]
      congr 1
      exact Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)
    rw [hbw, tensorProdPiEquiv_tmul]
    ext
    · simp [Module.Basis.baseChange_apply]
    · simp
  have hEW_inr : ∀ (k : Fin m) (j₂ : I₂),
      E_W (bW.baseChange T (Sum.inr ⟨k, j₂⟩)) =
        distA.symm (0, Pi.single k (E₂ k (b₂.baseChange T j₂))) := by
    intro k j₂
    change distA.symm ((E₁.prodMap (LinearMap.pi fun l => (E₂ l).comp (LinearMap.proj l)))
      (distA (bW.baseChange T (Sum.inr ⟨k, j₂⟩)))) = _
    congr 1
    have hbw : bW.baseChange T (Sum.inr ⟨k, j₂⟩) = (1 : T) ⊗ₜ[ℂ] (0, Pi.single k (b₂ j₂)) := by
      rw [Module.Basis.baseChange_apply]
      congr 1
      exact Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
        ((Module.Basis.prod_apply_inr_snd _ _ _).trans (Pi.basis_apply _ _))
    rw [hbw, tensorProdPiEquiv_tmul]
    ext
    · simp
    · rename_i l
      by_cases hlk : l = k
      · subst hlk
        simp [Pi.single_eq_same, Module.Basis.baseChange_apply]
      · simp [Pi.single_eq_of_ne hlk]
  have hdistA_coord_inl : ∀ (x : T ⊗[ℂ] W') (i₁ : I₁),
      (bW.baseChange T).repr x (Sum.inl i₁) = (b₁.baseChange T).repr (distA x).1 i₁ := by
    intro x i₁
    induction x using TensorProduct.inductionOn with
    | tmul t w =>
      obtain ⟨v₁, f⟩ := w
      rw [tensorProdPiEquiv_tmul, Module.Basis.baseChange_repr_tmul,
        Module.Basis.baseChange_repr_tmul, Module.Basis.prod_repr_inl]
    | add x y hx hy => simp only [map_add, Prod.fst_add, Finsupp.add_apply, hx, hy]
  have hdistA_coord_inr : ∀ (x : T ⊗[ℂ] W') (k : Fin m) (i₂ : I₂),
      (bW.baseChange T).repr x (Sum.inr ⟨k, i₂⟩) = (b₂.baseChange T).repr ((distA x).2 k) i₂ := by
    intro x k i₂
    induction x using TensorProduct.inductionOn with
    | tmul t w =>
      obtain ⟨v₁, f⟩ := w
      rw [tensorProdPiEquiv_tmul, Module.Basis.baseChange_repr_tmul,
        Module.Basis.baseChange_repr_tmul, Module.Basis.prod_repr_inr, Pi.basis_repr]
    | add x y hx hy => simp only [map_add, Prod.snd_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
  refine ⟨hGoodP, hGoodQ, hQP, hPQ, hPK, ?_, ?_, ?_, ?_⟩
  · intro i₁ j₁
    change p ((bW.baseChange T).repr (E_W (bW.baseChange T (Sum.inl j₁))) (Sum.inl i₁)) =
      p ((b₁.baseChange T).repr (E₁ (b₁.baseChange T j₁)) i₁)
    rw [hEW_inl, hdistA_coord_inl, distA.apply_symm_apply]
  · intro i₁ j₂
    obtain ⟨k, j₂'⟩ := j₂
    change p ((bW.baseChange T).repr (E_W (bW.baseChange T (Sum.inr ⟨k, j₂'⟩))) (Sum.inl i₁)) = 0
    rw [hEW_inr, hdistA_coord_inl, distA.apply_symm_apply, map_zero, Finsupp.zero_apply, map_zero]
  · intro i₂ j₁
    obtain ⟨k', i₂'⟩ := i₂
    change p ((bW.baseChange T).repr (E_W (bW.baseChange T (Sum.inl j₁))) (Sum.inr ⟨k', i₂'⟩)) = 0
    rw [hEW_inl, hdistA_coord_inr, distA.apply_symm_apply]
    simp
  · intro k k' i₂ j₂
    change p ((bW.baseChange T).repr (E_W (bW.baseChange T (Sum.inr ⟨k, j₂⟩))) (Sum.inr ⟨k', i₂⟩)) =
      if k' = k then p ((b₂.baseChange T).repr (E₂ k (b₂.baseChange T j₂)) i₂) else 0
    rw [hEW_inr, hdistA_coord_inr, distA.apply_symm_apply]
    by_cases hkk : k' = k
    · subst hkk
      simp [Pi.single_eq_same]
    · simp [hkk]

end HodgeAtoms
