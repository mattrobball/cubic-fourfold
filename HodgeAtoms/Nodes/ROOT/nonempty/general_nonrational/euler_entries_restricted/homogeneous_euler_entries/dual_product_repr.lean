module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalar_matrix_entries

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- If `f` pairs to `δ_{lj}` against the basis `e`, then the `j`-th coordinate of
`(x ⊗ r) ⋆ (e i ⊗ 1)` in the restricted finite dual product is `r * c x (e i) f`. -/
theorem restrictedFiniteDualProduct_repr_tmul
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R) (i j : I) (f : V)
    (hf : ∀ l, B (e l) f = if l = j then 1 else 0) (x : V) (r : R) :
    letI : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
    let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R |>.symm
    ((e.baseChange R).map flip).repr
      (restrictedFiniteDualProduct e B hB c (x ⊗ₜ[K] r) (e i ⊗ₜ[K] (1 : R))) j =
        r * c x (e i) f := by
  let : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
  intro flip
  let eN : Module.Basis I R (V ⊗[K] R) := (e.baseChange R).map flip
  have hcomm_smul (a : R) (z : V ⊗[K] R) :
      (TensorProduct.comm K R V).symm (a • z) = a • (TensorProduct.comm K R V).symm z :=
    flip.symm.map_smul a z
  have hpair : ∀ z : V ⊗[K] R,
      (B.baseChange R) ((TensorProduct.comm K R V).symm z) ((1 : R) ⊗ₜ[K] f) = eN.repr z j := by
    intro z
    conv_lhs => rw [nativeBaseChange_sum_repr e z]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    simp only [TensorProduct.comm_symm_tmul, LinearMap.BilinForm.baseChange_tmul, hf]
    simp [eN, flip]
    rfl
  have hx : x ⊗ₜ[K] r = r • (x ⊗ₜ[K] (1 : R)) := by
    rw [nativeSmul_tmul, mul_one]
  rw [hx, map_smul, LinearMap.smul_apply]
  change eN.repr (r • _) j = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hpair,
    restrictedFiniteDualProduct_pairing_arbitrary]

end HodgeAtoms
