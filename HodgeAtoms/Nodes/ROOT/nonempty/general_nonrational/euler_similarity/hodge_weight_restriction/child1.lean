module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Taking the `z^0` coefficient entrywise preserves the parameter-dependent
Hodge equivariance, before any restriction to the fixed subspace: `ev₀` commutes
with the substitution induced by `g` because `g` acts trivially on `z`, so the
`ev₀`-images of the matrix entries of `Ψ` still intertwine the `g`-action with the
transformed parameter `gτ̃` on the left. In coordinates this is
`Ψ₀|_{gτ̃}(g v) = g · Ψ₀|_{τ̃}(v)` for every `g` and `τ̃`, with no fixed-parameter
restriction. Here `A` plays the role of `Λ_z`, `B` of `Λ`, `ev₀ : A →ₐ[K] B` of the
evaluation at `z = 0`, `σ : τ̃ ↦ gτ̃` the substitution, `σ₀` its induced map on
`B`, `V` the cohomology of the blowup and `W` the direct sum of the base and
center copies; `Ψ₀` is any `B`-linear map whose matrix in the extended bases has
as entries the `ev₀`-images of the entries of `Ψ` (by `euler_intertwining.child2`
there is exactly one). -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child1"]
theorem hodgeWeightRestrictionChild1
    {K A B V W ι κ : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (bV : Module.Basis ι K V) (bW : Module.Basis κ K W)
    (ev₀ : A →ₐ[K] B) (σ : A →ₐ[K] A) (σ₀ : B →ₐ[K] B)
    (hcomm : ∀ f : A, ev₀ (σ f) = σ₀ (ev₀ f))
    (M : V →ₗ[K] V) (G : W →ₗ[K] W)
    (Ψ : A ⊗[K] V ≃ₗ[A] A ⊗[K] W)
    (Ψ₀ : B ⊗[K] V →ₗ[B] B ⊗[K] W)
    (hΨ₀ : ∀ i j,
      (bW.baseChange B).repr (Ψ₀ (bV.baseChange B j)) i =
        ev₀ ((bW.baseChange A).repr (Ψ (bV.baseChange A j)) i))
    (hΨ : ∀ y : A ⊗[K] V,
      (TensorProduct.map σ.toLinearMap LinearMap.id)
          (Ψ ((TensorProduct.map LinearMap.id M) y)) =
        (TensorProduct.map LinearMap.id G)
          (Ψ ((TensorProduct.map σ.toLinearMap LinearMap.id) y))) :
    ∀ y : B ⊗[K] V,
      (TensorProduct.map σ₀.toLinearMap LinearMap.id)
          (Ψ₀ ((TensorProduct.map LinearMap.id M) y)) =
        (TensorProduct.map LinearMap.id G)
          (Ψ₀ ((TensorProduct.map σ₀.toLinearMap LinearMap.id) y)) := by
  let evV : A ⊗[K] V →ₗ[K] B ⊗[K] V := TensorProduct.map ev₀.toLinearMap LinearMap.id
  let evW : A ⊗[K] W →ₗ[K] B ⊗[K] W := TensorProduct.map ev₀.toLinearMap LinearMap.id
  have hevW_smul : ∀ (a : A) (z : A ⊗[K] W), evW (a • z) = ev₀ a • evW z := by
    intro a z
    induction z using TensorProduct.inductionOn with
    | tmul a' w =>
      simp [evW, TensorProduct.smul_tmul', map_mul]
    | add x y hx hy =>
      simp [smul_add, map_add, hx, hy]
  have hevV_smul : ∀ (a : A) (z : A ⊗[K] V), evV (a • z) = ev₀ a • evV z := by
    intro a z
    induction z using TensorProduct.inductionOn with
    | tmul a' v =>
      simp [evV, TensorProduct.smul_tmul', map_mul]
    | add x y hx hy =>
      simp [smul_add, map_add, hx, hy]
  have hσ₀_smul : ∀ (b : B) (z : B ⊗[K] W),
      (TensorProduct.map σ₀.toLinearMap LinearMap.id) (b • z) =
        σ₀ b • (TensorProduct.map σ₀.toLinearMap LinearMap.id) z := by
    intro b z
    induction z using TensorProduct.inductionOn with
    | tmul b' w =>
      simp [TensorProduct.smul_tmul', map_mul]
    | add x y hx hy =>
      simp [smul_add, map_add, hx, hy]
  have hid_smul : ∀ (b : B) (z : B ⊗[K] W),
      (TensorProduct.map LinearMap.id G) (b • z) =
        b • (TensorProduct.map LinearMap.id G) z := by
    intro b z
    induction z using TensorProduct.inductionOn with
    | tmul b' w =>
      simp [TensorProduct.smul_tmul']
    | add x y hx hy =>
      simp [smul_add, map_add, hx, hy]
  have hrepr : ∀ (z : A ⊗[K] W) (i : κ),
      (bW.baseChange B).repr (evW z) i = ev₀ ((bW.baseChange A).repr z i) := by
    intro z i
    classical
    have hz : z = ∑ k ∈ ((bW.baseChange A).repr z).support,
        ((bW.baseChange A).repr z k) • bW.baseChange A k := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((bW.baseChange A).linearCombination_repr z).symm
    conv_lhs => rw [hz]
    rw [map_sum]
    have hterm : ∀ k : κ,
        evW (((bW.baseChange A).repr z k) • bW.baseChange A k) =
          ev₀ ((bW.baseChange A).repr z k) • bW.baseChange B k := by
      intro k
      rw [hevW_smul]
      simp [evW, Module.Basis.baseChange_apply]
    simp_rw [hterm, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hi : i ∈ ((bW.baseChange A).repr z).support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · intro hni
        exact (hni hi).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : (bW.baseChange A).repr z i = 0 := by
          simpa [Finsupp.mem_support_iff] using hi
        simp [h0]
      · intro k hk
        have hki : k ≠ i := fun h => hi (h ▸ hk)
        simp [hki]
  have hevΨ : ∀ x : A ⊗[K] V, evW (Ψ x) = Ψ₀ (evV x) := by
    intro x
    have hx : x = ∑ j ∈ ((bV.baseChange A).repr x).support,
        ((bV.baseChange A).repr x j) • bV.baseChange A j := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((bV.baseChange A).linearCombination_repr x).symm
    rw [hx, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hevW_smul, hevV_smul, map_smul]
    congr 1
    apply (bW.baseChange B).repr.injective
    ext i
    rw [hrepr, ← hΨ₀ i j]
    simp [evV, Module.Basis.baseChange_apply]
  have hevW_σ : ∀ z : A ⊗[K] W,
      evW ((TensorProduct.map σ.toLinearMap LinearMap.id) z) =
        (TensorProduct.map σ₀.toLinearMap LinearMap.id) (evW z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a w =>
      simp [evW, hcomm]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  have hevW_G : ∀ z : A ⊗[K] W,
      evW ((TensorProduct.map LinearMap.id G) z) =
        (TensorProduct.map LinearMap.id G) (evW z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a w =>
      simp [evW]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  have h1 : ∀ v : V,
      (TensorProduct.map σ₀.toLinearMap LinearMap.id)
          (Ψ₀ ((TensorProduct.map LinearMap.id M) ((1 : B) ⊗ₜ[K] v))) =
        (TensorProduct.map LinearMap.id G)
          (Ψ₀ ((TensorProduct.map σ₀.toLinearMap LinearMap.id) ((1 : B) ⊗ₜ[K] v))) := by
    intro v
    have h := congrArg evW (hΨ ((1 : A) ⊗ₜ[K] v))
    rw [hevW_σ, hevW_G, hevΨ, hevΨ] at h
    simpa [evV] using h
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul b v =>
    have hL : (TensorProduct.map LinearMap.id M) (b ⊗ₜ[K] v) =
        b • (TensorProduct.map LinearMap.id M) ((1 : B) ⊗ₜ[K] v) := by
      simp [TensorProduct.smul_tmul']
    have hR : (TensorProduct.map σ₀.toLinearMap LinearMap.id) (b ⊗ₜ[K] v) =
        σ₀ b • (TensorProduct.map σ₀.toLinearMap LinearMap.id) ((1 : B) ⊗ₜ[K] v) := by
      simp [TensorProduct.smul_tmul']
    rw [hL, map_smul, hσ₀_smul, hR, map_smul, hid_smul, h1 v]
  | add x y hx hy =>
    simp [map_add, hx, hy]

end HodgeAtoms
