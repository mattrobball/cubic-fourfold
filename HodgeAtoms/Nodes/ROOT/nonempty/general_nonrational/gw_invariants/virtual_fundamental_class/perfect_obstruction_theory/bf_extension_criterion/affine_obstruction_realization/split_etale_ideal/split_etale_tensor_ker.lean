module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Pure algebra tensor kernel computation: for a square-zero algebra
extension `E` of `S` by `J` (via a linear splitting `e`), the kernel of the
projection `B ⊗[S] E → B` is the image of `B ⊗[S] J`. Step of
`split_square_zero_etale_ideal`. -/
theorem splitEtale_tensor_ker {S B E J : Type u} [CommRing S] [CommRing B] [CommRing E]
    [AddCommGroup J] [Algebra S B] [Algebra S E] [Module S J]
    (e : E ≃ₗ[S] S × J) (he_alg : ∀ s : S, algebraMap S E s = e.symm (s, 0)) :
    ∃ (Φ : (B ⊗[S] J) →ₗ[S] (B ⊗[S] E)) (πB : (B ⊗[S] E) →ₗ[S] B),
      (∀ b j, Φ (b ⊗ₜ j) = b ⊗ₜ (e.symm (0, j))) ∧
      (∀ b x, πB (b ⊗ₜ x) = b * algebraMap S B ((e x).1)) ∧
      Function.Injective Φ ∧
      (∀ x : B ⊗[S] E, πB x = 0 ↔ ∃ t, Φ t = x) := by
  let inrE : J →ₗ[S] E :=
    e.symm.toLinearMap.comp (LinearMap.inr S S J)
  let πE : E →ₗ[S] S := (LinearMap.fst S S J).comp e.toLinearMap
  let σE : E →ₗ[S] J := (LinearMap.snd S S J).comp e.toLinearMap
  have inrE_apply : ∀ j, inrE j = e.symm (0, j) := fun j => rfl
  have hπinr : ∀ j, πE (inrE j) = 0 := by
    intro j
    show (e (e.symm (0, j))).1 = 0
    rw [LinearEquiv.apply_symm_apply]
  have hσinr : ∀ j, σE (inrE j) = j := by
    intro j
    show (e (e.symm (0, j))).2 = j
    rw [LinearEquiv.apply_symm_apply]
  have hπalg : ∀ s, πE (algebraMap S E s) = s := by
    intro s
    show (e (algebraMap S E s)).1 = s
    rw [he_alg, LinearEquiv.apply_symm_apply]
  let Φ : (B ⊗[S] J) →ₗ[S] (B ⊗[S] E) :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun j => b ⊗ₜ (inrE j)
            map_add' := by
              intro j₁ j₂
              simp [map_add, TensorProduct.tmul_add]
            map_smul' := by
              intro t j
              simp only [RingHom.id_apply]
              rw [map_smul]
              exact TensorProduct.tmul_smul (R := S) t b (inrE j) }
        map_add' := by
          intro b₁ b₂
          ext j
          simp [TensorProduct.add_tmul]
        map_smul' := by
          intro t b
          ext j
          simp only [RingHom.id_apply, LinearMap.smul_apply]
          show (t • b) ⊗ₜ[S] inrE j = t • (b ⊗ₜ[S] inrE j)
          rw [TensorProduct.smul_tmul'] }
  have hΦ : ∀ b j, Φ (b ⊗ₜ j) = b ⊗ₜ (e.symm (0, j)) := fun b j => rfl
  let πB : (B ⊗[S] E) →ₗ[S] B :=
    (TensorProduct.rid S B).toLinearMap.comp (πE.lTensor B)
  have hπB : ∀ b x, πB (b ⊗ₜ x) = b * algebraMap S B ((e x).1) := by
    intro b x
    show TensorProduct.rid S B (πE.lTensor B (b ⊗ₜ x)) = _
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact (Algebra.smul_def (πE x) b).trans (mul_comm _ _)
  refine ⟨Φ, πB, hΦ, hπB, ?_, ?_⟩
  · -- injective via σ tensor
    let Ψ : (B ⊗[S] E) →ₗ[S] (B ⊗[S] J) := σE.lTensor B
    have hΨΦ : Ψ.comp Φ = LinearMap.id := by
      apply TensorProduct.ext'
      intro b j
      show Ψ (b ⊗ₜ (e.symm (0, j))) = b ⊗ₜ j
      rw [LinearMap.lTensor_tmul]
      congr 1
      exact hσinr j
    intro x y hxy
    have h := congrArg Ψ hxy
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hΨΦ] at h
    simpa using h
  · -- decomposition
    let σ : (B ⊗[S] E) →ₗ[S] (B ⊗[S] J) := σE.lTensor B
    have hdecomp : ∀ x : B ⊗[S] E, x = Φ (σ x) + (πB x) ⊗ₜ (1 : E) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
          have h1 : Φ (σ (x + y)) + (πB (x + y)) ⊗ₜ (1 : E) =
              (Φ (σ x) + (πB x) ⊗ₜ (1 : E)) + (Φ (σ y) + (πB y) ⊗ₜ (1 : E)) := by
            rw [map_add σ x y, map_add Φ, map_add πB, TensorProduct.add_tmul]
            abel
          exact (congrArg₂ (· + ·) hx hy).trans h1.symm
      | tmul b y =>
          obtain ⟨s, j, hsy⟩ : ∃ s j, e y = (s, j) := ⟨(e y).1, (e y).2, Prod.ext rfl rfl⟩
          have hy : y = algebraMap S E s + inrE j := by
            have h1 : y = e.symm (s, j) := by
              rw [← hsy]
              exact (LinearEquiv.symm_apply_apply e y).symm
            rw [h1, he_alg s]
            show e.symm (s, j) = e.symm (s, 0) + e.symm (0, j)
            rw [← map_add]
            congr 1
            ext <;> simp
          have hσ : σ (b ⊗ₜ y) = b ⊗ₜ j := by
            show σE.lTensor B (b ⊗ₜ y) = _
            rw [LinearMap.lTensor_tmul]
            congr 1
            show (e y).2 = j
            rw [hsy]
          have hπ : πB (b ⊗ₜ y) = b * algebraMap S B s := by
            rw [hπB, hsy]
          have hfin : b ⊗ₜ[S] (algebraMap S E s) = (b * algebraMap S B s) ⊗ₜ[S] (1 : E) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.tmul_smul (R := S)]
            exact congrArg (· ⊗ₜ[S] (1 : E))
              ((Algebra.smul_def s b).trans ((mul_comm _ _).trans
                ((by rw [mul_one] : b * (algebraMap S B s * 1) = b * algebraMap S B s).symm.trans
                  (congrArg (b * ·) (Algebra.smul_def s (1 : B))).symm)))
          rw [hσ, hπ, hy, TensorProduct.tmul_add, hΦ b j, hfin]
          exact add_comm _ _
    intro x
    constructor
    · intro hx
      exact ⟨σ x, by have h := hdecomp x; rw [hx] at h; simpa using h.symm⟩
    · rintro ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
      | tmul b j =>
          rw [hΦ, hπB]
          show b * algebraMap S B ((e (e.symm (0, j))).1) = 0
          rw [LinearEquiv.apply_symm_apply]
          simp

end HodgeAtoms.Stack
