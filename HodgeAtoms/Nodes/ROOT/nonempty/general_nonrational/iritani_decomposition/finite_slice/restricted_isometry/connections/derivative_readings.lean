module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.tensor_coefficient_basis

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- Read all three derivatives in the integral coordinates in which uniqueness
of the Fourier comparison is available. -/
theorem finiteSlice_integral_derivative_readings
    {A B T X Z K I L J P : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup X] [Module ℂ X] [AddCommGroup Z] [Module ℂ Z]
    [Fintype K] [Fintype I] [Fintype L] [Fintype J]
    (e : A ≃ₐ[ℂ] B) (ι : (I ⊕ (J × L)) ≃ K)
    (bT : Module.Basis K ℂ T) (bX : Module.Basis I ℂ X) (bZ : Module.Basis L ℂ Z)
    (a : P → A → ℂ) (c : P → B →ₗ[ℂ] ℂ) (s : P → ℤ)
    (hc : ∀ p x, c p (e x) = s p • a p x)
    (f : B ⊗[ℂ] T) (g : B ⊗[ℂ] X) (h : J → B ⊗[ℂ] Z)
    (Ψ : Module.End A ((I ⊕ (J × L)) → A)) :
    let R := I ⊕ (J × L)
    (∀ x y : R → A,
      (∀ p, tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ T B).symm f) =
        s p • ∑ i, a p (x i) • bT (ι i)) →
      (∀ p, tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ X B).symm g) =
        s p • ∑ i, a p (y (.inl i)) • bX i) →
      (∀ j p, tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ Z B).symm (h j)) =
        s p • ∑ i, a p (y (.inr (j,i))) • bZ i) →
      Ψ x = y) →
    ∃ x y : R → A, Ψ x = y ∧
      f = ∑ k, e (x (ι.symm k)) ⊗ₜ[ℂ] bT k ∧
      g = ∑ i, e (y (.inl i)) ⊗ₜ[ℂ] bX i ∧
      ∀ j, h j = ∑ i, e (y (.inr (j,i))) ⊗ₜ[ℂ] bZ i := by
  intro R graph
  have expand {V U : Type} [AddCommGroup V] [Module ℂ V] [Fintype U]
      (b : Module.Basis U ℂ V) (v : B ⊗[ℂ] V) :
      v = ∑ i, (Algebra.TensorProduct.basis B b).repr v i ⊗ₜ[ℂ] b i := by
    conv_lhs => rw [← (Algebra.TensorProduct.basis B b).sum_repr v]
    exact Finset.sum_congr rfl fun i _ =>
      Algebra.TensorProduct.basis_repr_symm_apply' (b := b) _ i
  have read {V U : Type} [AddCommGroup V] [Module ℂ V] [Fintype U]
      (b : Module.Basis U ℂ V) (v : B ⊗[ℂ] V) (p : P) :
      tensorCoefficient LinearMap.id (c p) ((TensorProduct.comm ℂ V B).symm v) =
        s p • ∑ i, a p (e.symm ((Algebra.TensorProduct.basis B b).repr v i)) • b i := by
    rw [tensorCoefficient_comm_basis b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.id_apply, ← smul_assoc, ← hc, AlgEquiv.apply_symm_apply]
  let x : R → A := fun i => e.symm ((Algebra.TensorProduct.basis B bT).repr f (ι i))
  let y : R → A := Sum.elim (fun i => e.symm ((Algebra.TensorProduct.basis B bX).repr g i))
    (fun ji => e.symm ((Algebra.TensorProduct.basis B bZ).repr (h ji.1) ji.2))
  refine ⟨x, y, graph x y ?_ (read bX g) (fun j => read bZ (h j)), ?_, ?_, ?_⟩
  · intro p
    rw [read bT f, ← Equiv.sum_comp ι (fun i =>
      a p (e.symm ((Algebra.TensorProduct.basis B bT).repr f i)) • bT i)]
  · simpa only [x, Equiv.apply_symm_apply, AlgEquiv.apply_symm_apply] using expand bT f
  · simpa only [y, Sum.elim_inl, AlgEquiv.apply_symm_apply] using expand bX g
  · intro j
    simpa only [y, Sum.elim_inr, AlgEquiv.apply_symm_apply] using expand bZ (h j)

end HodgeAtoms
