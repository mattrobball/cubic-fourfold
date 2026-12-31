module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.BilinearForm.Properties

public section

open scoped TensorProduct
open Module
open LinearMap (BilinForm)

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.structure_constant_uniqueness.graded_pairing_reconstruction.scalar_extension_left_dual_reconstruction"]
theorem HodgeAtoms.scalar_extension_left_dual_reconstruction
    {K : Type*} [Field K]
    {R : Type*} [Ring R] [Algebra K R]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Basis I K V) (B : BilinForm K V) (hB : B.Nondegenerate)
    (P : (R ⊗[K] V) → (R ⊗[K] V) → R)
    (hPadd : ∀ z w y, P (z + w) y = P z y + P w y)
    (hP : ∀ a x i,
      P (a ⊗ₜ[K] x) (1 ⊗ₜ[K] e i) = a * algebraMap K R (B x (e i)))
    (z : R ⊗[K] V) :
    z = ∑ i, P z (1 ⊗ₜ[K] e i) ⊗ₜ[K] B.dualBasis hB e i := by
  let d : Basis I K V := B.dualBasis hB e
  have hPzero : ∀ y, P 0 y = 0 := by
    intro y
    have h := hPadd (0 : R ⊗[K] V) 0 y
    have h' : P 0 y + P 0 y = P 0 y := by simpa using h.symm
    have h'' : P 0 y + P 0 y = P 0 y + 0 := by simpa using h'
    exact add_left_cancel h''
  have hcoeff : ∀ (z : R ⊗[K] V) (i : I),
      P z (1 ⊗ₜ[K] e i) = (d.baseChange R).repr z i := by
    intro z i
    induction z using TensorProduct.induction_on with
    | zero => simp [hPzero]
    | tmul a x =>
        rw [hP a x i, Module.Basis.baseChange_repr_tmul,
          LinearMap.BilinForm.dualBasis_repr_apply]
        simpa only [Algebra.smul_def] using
          (Algebra.commutes (B x (e i)) a).symm
    | add x y hx hy =>
        rw [hPadd x y (1 ⊗ₜ[K] e i)]
        simp only [hx, hy, map_add, Finsupp.add_apply]
  calc
    z = ∑ i, (d.baseChange R).repr z i • (d.baseChange R) i :=
      (d.baseChange R).sum_repr z |>.symm
    _ = ∑ i, P z (1 ⊗ₜ[K] e i) ⊗ₜ[K] d i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hcoeff z i, Module.Basis.baseChange_apply]
      rw [TensorProduct.smul_tmul']
      simp
