module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.scalar_matrix_entries

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- Coordinates of a matrix representing multiplication by a vector in the native
tensor order, expressed using its coefficients and the dual structure constants. -/
theorem translatedEulerAmbientEntry {K R V I : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R) (E : V ⊗[K] R)
    (w : I → R) (hE : E = ∑ i, e i ⊗ₜ[K] w i) (M : I → I → R)
    (hM : ∀ j, TensorProduct.comm K V R
        (restrictedFiniteDualProduct e B hB c E (e j ⊗ₜ[K] (1 : R))) =
      ∑ i, M i j ⊗ₜ[K] e i) (l j : I) :
    M l j = ∑ i, ∑ k, w i * c (e i) (e j) (e k) *
      algebraMap K R (e.repr (B.dualBasis hB e k) l) := by
  let : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let flip := (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R
  have hcoeff : (e.baseChange R).repr (∑ i, M i j ⊗ₜ[K] e i) l = M l j := by
    simp only [map_sum, Finsupp.finsetSum_apply, Module.Basis.baseChange_repr_tmul,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp
  rw [← hcoeff, ← hM, hE, map_sum, LinearMap.sum_apply, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : e i ⊗ₜ[K] w i = w i • (e i ⊗ₜ[K] (1 : R)) := by
    rw [nativeSmul_tmul, mul_one]
  rw [hw, map_smul, LinearMap.smul_apply, restrictedFiniteDualProduct_basis,
    Finset.smul_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  change (e.baseChange R).repr (flip (_ • _)) l = _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  change (e.baseChange R).repr (TensorProduct.comm K R V |>.symm <| _) l = _
  rw [TensorProduct.comm_symm_tmul, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]

end HodgeAtoms
