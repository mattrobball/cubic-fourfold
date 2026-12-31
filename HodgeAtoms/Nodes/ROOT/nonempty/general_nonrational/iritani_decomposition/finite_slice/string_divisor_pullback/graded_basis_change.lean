module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.graded_basis_component
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- Change of homogeneous basis in the coefficient algebra: if `phi` is a homogeneous basis of a
graded direct sum and `bs` is a family of homogeneous vectors of degrees `δ`, then the
coordinates `u l = ∑ i, (phi.repr (bs i)) l • t i` of the vectors `t i` are homogeneous of the
degrees of `phi`, and the tensor sum `∑ l, phi l ⊗ u l` equals `∑ i, bs i ⊗ t i`. -/
theorem graded_basis_change
    {V : ℕ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    {L : ℕ} (phi : Module.Basis (Fin (L + 1)) ℂ (⨁ q, V q))
    (deg : Fin (L + 1) → ℕ)
    (hphi : ∀ l q, q ≠ deg l → (phi l) q = 0)
    {I : Type} [Fintype I] (bs : I → ⨁ q, V q) (δ : I → ℕ)
    (hbs : ∀ i q, q ≠ δ i → (bs i) q = 0)
    {A : Type} [Ring A] [Algebra ℂ A]
    (grading : ℤ × ZMod 2 → Submodule ℂ A)
    (t : I → A)
    (ht : ∀ i, t i ∈ grading (2 - (δ i : ℤ), ((δ i : ℤ) : ZMod 2))) :
    (∀ l : Fin (L + 1), (∑ i, phi.repr (bs i) l • t i) ∈
        grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2))) ∧
      (∑ l : Fin (L + 1), phi l ⊗ₜ[ℂ] (∑ i, phi.repr (bs i) l • t i) =
        ∑ i : I, bs i ⊗ₜ[ℂ] t i) := by
  constructor
  · intro l
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hc : phi.repr (bs i) l = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · have hne := directSum_component_ne_zero_of_repr_ne_zero phi deg hphi (bs i) l hc
      have hdeg : δ i = deg l := by
        by_contra hne'
        exact hne (hbs i (deg l) (fun h => hne' h.symm))
      have hti := ht i
      rw [hdeg] at hti
      exact Submodule.smul_mem (grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2)))
        (phi.repr (bs i) l) hti
  · calc ∑ l : Fin (L + 1), phi l ⊗ₜ[ℂ] (∑ i, phi.repr (bs i) l • t i)
        = ∑ l : Fin (L + 1), ∑ i : I, phi l ⊗ₜ[ℂ] (phi.repr (bs i) l • t i) := by
            simp only [TensorProduct.tmul_sum]
      _ = ∑ l : Fin (L + 1), ∑ i : I,
            phi.repr (bs i) l • (phi l ⊗ₜ[ℂ] t i) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.tmul_smul]
      _ = ∑ i : I, ∑ l : Fin (L + 1),
            phi.repr (bs i) l • (phi l ⊗ₜ[ℂ] t i) := by
            rw [Finset.sum_comm]
      _ = ∑ i : I, (∑ l : Fin (L + 1), phi.repr (bs i) l • phi l) ⊗ₜ[ℂ] t i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      _ = ∑ i : I, bs i ⊗ₜ[ℂ] t i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [phi.sum_repr (bs i)]

end HodgeAtoms
