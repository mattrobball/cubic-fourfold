module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The entries of a composite of linear maps in terms of the entries of the factors. -/
private theorem repr_apply_eq_sum {R M N ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (bM : Module.Basis ι R M) (bN : Module.Basis κ R N)
    (g : N →ₗ[R] M) (x : N) (k : ι) :
    bM.repr (g x) k = (bN.repr x).sum fun i a => a * bM.repr (g (bN i)) k := by
  conv_lhs => rw [← bN.linearCombination_repr x]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]

/-- If the entries of `f₀`, `g₀` are the `ev`-images of those of `f`, `g`, and `g ∘ f = id`,
then `g₀ ∘ f₀` fixes the basis. -/
private theorem comp_basis_eq {R S M N M' N' ι κ : Type*} [Ring R] [Ring S] (ev : R →+* S)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    (bM : Module.Basis ι R M) (bN : Module.Basis κ R N)
    (bM' : Module.Basis ι S M') (bN' : Module.Basis κ S N')
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (f₀ : M' →ₗ[S] N') (g₀ : N' →ₗ[S] M')
    (hf : ∀ i j, bN'.repr (f₀ (bM' j)) i = ev (bN.repr (f (bM j)) i))
    (hg : ∀ k i, bM'.repr (g₀ (bN' i)) k = ev (bM.repr (g (bN i)) k))
    (hgf : ∀ x, g (f x) = x) (j : ι) : g₀ (f₀ (bM' j)) = bM' j := by
  apply bM'.repr.injective
  ext k
  have hc : bN'.repr (f₀ (bM' j)) =
      (bN.repr (f (bM j))).mapRange ev ev.map_zero := by
    ext i
    simp [hf]
  rw [repr_apply_eq_sum bM' bN' g₀, hc, Finsupp.sum_mapRange_index (by simp)]
  simp only [hg, ← map_mul]
  have h := repr_apply_eq_sum bM bN g (f (bM j)) k
  rw [hgf] at h
  rw [← map_finsuppSum, ← h]
  simp only [Module.Basis.repr_self]
  by_cases hjk : j = k <;> simp [hjk]

/-- Specialization at `z = 0` of Iritani's decomposition map is an isomorphism whose inverse is
obtained by applying `ev₀` entrywise to the matrix of `Ψ⁻¹`.
Same linear-algebra setting as `iritaniSpecializedDecompositionMap` (the map `Ψ₀` of
`euler_intertwining.child2`): `V` is the cohomology of the blowup, `W` the direct sum of the
cohomology of the base and the center copies, with bases `bV`, `bW`; `A` plays the role of `Λ_z`,
`B` of `Λ`, and `ev₀ : A →+* B` of the evaluation at `z = 0`.
Here `Ψ` is an isomorphism, and `Ψ₀` is any `B`-linear map whose matrix in the extended bases has
as entries the `ev₀`-images of the entries of the matrix of `Ψ` (by `child2` there is exactly one).
Then `Ψ₀` is an isomorphism, and the matrix of its inverse has as entries the `ev₀`-images of the
entries of the matrix of `Ψ⁻¹`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child3"]
theorem iritaniSpecializedDecompositionMap_isIso
    {K A B V W ι κ : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (bV : Module.Basis ι K V) (bW : Module.Basis κ K W)
    (ev₀ : A →+* B) (Ψ : A ⊗[K] V ≃ₗ[A] A ⊗[K] W)
    (Ψ₀ : B ⊗[K] V →ₗ[B] B ⊗[K] W)
    (hΨ₀ : ∀ i j,
      (bW.baseChange B).repr (Ψ₀ (bV.baseChange B j)) i =
        ev₀ ((bW.baseChange A).repr (Ψ (bV.baseChange A j)) i)) :
    ∃ e : B ⊗[K] V ≃ₗ[B] B ⊗[K] W, (e : B ⊗[K] V →ₗ[B] B ⊗[K] W) = Ψ₀ ∧
      ∀ j i,
        (bV.baseChange B).repr (e.symm (bW.baseChange B j)) i =
          ev₀ ((bV.baseChange A).repr (Ψ.symm (bW.baseChange A j)) i) := by
  let col (j : κ) : B ⊗[K] V := (bV.baseChange B).repr.symm
    (((bV.baseChange A).repr (Ψ.symm (bW.baseChange A j))).mapRange ev₀ ev₀.map_zero)
  let Ψ₁ : B ⊗[K] W →ₗ[B] B ⊗[K] V := (bW.baseChange B).constr ℕ col
  have hΨ₁ : ∀ k i, (bV.baseChange B).repr (Ψ₁ (bW.baseChange B i)) k =
      ev₀ ((bV.baseChange A).repr (Ψ.symm (bW.baseChange A i)) k) := by
    intro k i
    simp only [Ψ₁, Module.Basis.constr_basis, col, LinearEquiv.apply_symm_apply,
      Finsupp.mapRange_apply]
  have h1 : ∀ j, Ψ₁ (Ψ₀ (bV.baseChange B j)) = bV.baseChange B j :=
    comp_basis_eq ev₀ (bV.baseChange A) (bW.baseChange A) (bV.baseChange B) (bW.baseChange B)
      Ψ.toLinearMap Ψ.symm.toLinearMap Ψ₀ Ψ₁ hΨ₀ hΨ₁ (fun x => Ψ.symm_apply_apply x)
  have h2 : ∀ j, Ψ₀ (Ψ₁ (bW.baseChange B j)) = bW.baseChange B j :=
    comp_basis_eq ev₀ (bW.baseChange A) (bV.baseChange A) (bW.baseChange B) (bV.baseChange B)
      Ψ.symm.toLinearMap Ψ.toLinearMap Ψ₁ Ψ₀ hΨ₁ hΨ₀ (fun x => Ψ.apply_symm_apply x)
  refine ⟨LinearEquiv.ofLinearMap Ψ₀ Ψ₁ ?_ ?_, rfl, ?_⟩
  · apply (bW.baseChange B).ext
    intro j
    exact h2 j
  · apply (bV.baseChange B).ext
    intro j
    exact h1 j
  · intro j i
    exact hΨ₁ i j

end HodgeAtoms
