module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Basis.Bilinear
public meta import HodgeAtoms.Blueprint.Attr

/-!
Private lower DATA candidate on the parent's native V tensor K R carrier. The coefficient
trilinear map remains explicit generic input; this file does not identify arbitrary
coefficients with GW invariants.
-/

public section

open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Build the coefficient-linear product on the parent's native V tensor K R carrier
from a K-trilinear coefficient map. The finite dual-basis construction is performed
on scalar extension and transported through Mathlib's tensor commutation equivalence.
-/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product"]
noncomputable def restrictedFiniteDualProduct
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R) :
    letI : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
    (V ⊗[K] R) →ₗ[R] (V ⊗[K] R) →ₗ[R] (V ⊗[K] R) := by
  let : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R |>.symm
  let eR : Module.Basis I R (R ⊗[K] V) := e.baseChange R
  let eNative : Module.Basis I R (V ⊗[K] R) := eR.map flip
  exact eNative.constr R (fun i =>
    eNative.constr R (fun j =>
      ∑ k, (c (e i) (e j) (e k)) •
        (flip ((1 : R) ⊗ₜ[K] (B.dualBasis hB e) k))))

/-- On native scalar-extended basis inputs, the constructed DATA is the defining
finite sum, transported from the left-dual basis by tensor commutation. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product_basis"]
theorem restrictedFiniteDualProduct_basis
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (i j : I) :
    letI : Module R (V ⊗[K] R) := (TensorProduct.comm K R V).symm.toAddEquiv.module R
    restrictedFiniteDualProduct e B hB c
      (e i ⊗ₜ[K] (1 : R)) (e j ⊗ₜ[K] (1 : R)) =
        ∑ k, (c (e i) (e j) (e k)) •
          ((B.dualBasis hB e k) ⊗ₜ[K] (1 : R)) := by
  let : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R |>.symm
  let eNative : Module.Basis I R (V ⊗[K] R) := (e.baseChange R).map flip
  have hi : (e i) ⊗ₜ[K] (1 : R) = eNative i := by
    simp only [eNative, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change (e i) ⊗ₜ[K] (1 : R) = (TensorProduct.comm K V R).symm ((1 : R) ⊗ₜ[K] e i)
    exact (TensorProduct.comm_symm_tmul (R := K) (M := V) (N := R) (e i) (1 : R)).symm
  have hj : (e j) ⊗ₜ[K] (1 : R) = eNative j := by
    simp only [eNative, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change (e j) ⊗ₜ[K] (1 : R) = (TensorProduct.comm K V R).symm ((1 : R) ⊗ₜ[K] e j)
    exact (TensorProduct.comm_symm_tmul (R := K) (M := V) (N := R) (e j) (1 : R)).symm
  change
    ((eNative.constr R (fun a =>
      eNative.constr R (fun b =>
        ∑ d, (c (e a) (e b) (e d)) •
          (flip ((1 : R) ⊗ₜ[K] (B.dualBasis hB e) d)))))
      (e i ⊗ₜ[K] (1 : R)) (e j ⊗ₜ[K] (1 : R))) = _
  rw [hi, hj, Module.Basis.constr_basis, Module.Basis.constr_basis]
  have hflip (v : V) : flip ((1 : R) ⊗ₜ[K] v) = v ⊗ₜ[K] (1 : R) := by
    change (TensorProduct.comm K V R).symm ((1 : R) ⊗ₜ[K] v) = v ⊗ₜ[K] (1 : R)
    exact TensorProduct.comm_symm_tmul (R := K) (M := V) (N := R) v (1 : R)
  simp_rw [hflip]

/-- The transported pairing of the constructed basis-pair value against a native
basis vector recovers the trilinear coefficient by the left-dual-basis relation. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product_pairing"]
theorem restrictedFiniteDualProduct_pairing
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R)
    (i j k : I) :
    (B.baseChange R)
      ((TensorProduct.comm K R V).symm
        (restrictedFiniteDualProduct e B hB c
          (e i ⊗ₜ[K] (1 : R)) (e j ⊗ₜ[K] (1 : R))))
      ((1 : R) ⊗ₜ[K] e k) = c (e i) (e j) (e k) := by
  let : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  rw [restrictedFiniteDualProduct_basis]
  change (B.baseChange R)
    (TensorProduct.comm K V R
      (∑ a, (c (e i) (e j) (e a)) • ((B.dualBasis hB e a) ⊗ₜ[K] (1 : R))))
    ((1 : R) ⊗ₜ[K] e k) = _
  have hcomm (r : R) (x : V ⊗[K] R) :
      TensorProduct.comm K V R (r • x) = r • TensorProduct.comm K V R x := by
    exact (TensorProduct.comm K V R).toAddEquiv.linearEquiv R |>.map_smul r x
  simp [hcomm, TensorProduct.comm_tmul, LinearMap.BilinForm.baseChange_tmul,
    LinearMap.BilinForm.apply_dualBasis_left]

/-- The native pairing of the restricted finite-dual product recovers its supplied
trilinear coefficient on arbitrary cohomology classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product.restricted_finite_dual_product_pairing_arbitrary"]
theorem restrictedFiniteDualProduct_pairing_arbitrary
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V) (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R) (v w z : V) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    (B.baseChange R)
      ((TensorProduct.comm K R V).symm
        (restrictedFiniteDualProduct e B hB c
          (v ⊗ₜ[K] (1 : R)) (w ⊗ₜ[K] (1 : R))))
      ((1 : R) ⊗ₜ[K] z) = c v w z := by
  let : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let eR : Module.Basis I R (R ⊗[K] V) := e.baseChange R
  let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R |>.symm
  let eNative : Module.Basis I R (V ⊗[K] R) := eR.map flip
  have hcoord (x : V) (i : I) :
      eNative.repr (x ⊗ₜ[K] (1 : R)) i = algebraMap K R (e.repr x i) := by
    change (eR.repr (TensorProduct.comm K V R (x ⊗ₜ[K] (1 : R)))) i = _
    simp [eR, TensorProduct.comm_tmul, Algebra.algebraMap_eq_smul_one]
  have hnative (i : I) : eNative i = e i ⊗ₜ[K] (1 : R) := by
    change flip (eR i) = _
    rw [Module.Basis.baseChange_apply]
    change TensorProduct.comm K R V ((1 : R) ⊗ₜ[K] e i) = _
    exact TensorProduct.comm_tmul (R := K) (M := R) (N := V) (1 : R) (e i)
  have hfirst (x : V) :
      x ⊗ₜ[K] (1 : R) =
        ∑ i, (algebraMap K R (e.repr x i)) • (e i ⊗ₜ[K] (1 : R)) := by
    rw [← eNative.sum_repr (x ⊗ₜ[K] (1 : R))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoord, hnative]
  have hthird (x : V) :
      (1 : R) ⊗ₜ[K] x =
        ∑ i, (algebraMap K R (e.repr x i)) • ((1 : R) ⊗ₜ[K] e i) := by
    have h := eR.sum_repr ((1 : R) ⊗ₜ[K] x)
    simpa [eR] using h.symm
  have hcomm_smul (a : R) (x : V ⊗[K] R) :
      (TensorProduct.comm K R V).symm (a • x) =
        a • (TensorProduct.comm K R V).symm x := by
    change flip.symm (a • x) = _
    exact flip.symm.map_smul a x
  have hcomm_sum (f : I → V ⊗[K] R) :
      (TensorProduct.comm K R V).symm (∑ i, f i) =
        ∑ i, (TensorProduct.comm K R V).symm (f i) := by
    exact map_sum (TensorProduct.comm K R V).symm f Finset.univ
  have hcomm_w (d : I) :
      (TensorProduct.comm K R V).symm
          ((algebraMap K R (e.repr w d)) •
            ∑ i, (algebraMap K R (e.repr v i)) •
              (restrictedFiniteDualProduct e B hB c (e i ⊗ₜ[K] (1 : R)))
                (e d ⊗ₜ[K] (1 : R))) =
        (algebraMap K R (e.repr w d)) •
          (TensorProduct.comm K R V).symm
            (∑ i, (algebraMap K R (e.repr v i)) •
              (restrictedFiniteDualProduct e B hB c (e i ⊗ₜ[K] (1 : R)))
                (e d ⊗ₜ[K] (1 : R))) := by
    exact hcomm_smul _ _
  conv_lhs => rw [hfirst v, hfirst w, hthird z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp_rw [hcomm_w, hcomm_sum, hcomm_smul, LinearMap.map_smul₂]
  have hbasis (i j k : I) := restrictedFiniteDualProduct_pairing e B hB c i j k
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp_rw [hbasis]
  conv_rhs => rw [← e.sum_repr v, ← e.sum_repr w, ← e.sum_repr z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Algebra.smul_def]
  simp


private theorem baseChange_repr_eq_pairing
    {K : Type*} [Field K]
    {R : Type*} [CommRing R] [Algebra K R]
    {V : Type*} [AddCommGroup V] [Module K V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Module.Basis I K V)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (x : R ⊗[K] V) (i : I) :
    (e.baseChange R).repr x i =
      (B.baseChange R) x ((1 : R) ⊗ₜ[K] (B.flip.dualBasis hB.flip e i)) := by
  let d := B.flip.dualBasis hB.flip e
  have hdual : B.dualBasis hB d = e := by
    dsimp [d]
    exact B.dualBasis_dualBasis_flip hB e
  have hcoord (v : V) : e.repr v i = B v (d i) := by
    rw [← hdual]
    exact LinearMap.BilinForm.dualBasis_repr_apply hB d v i
  refine TensorProduct.inductionOn x ?_ ?_
  · intro r v
    rw [Module.Basis.baseChange_repr_tmul, LinearMap.BilinForm.baseChange_tmul, mul_one,
      hcoord]
  · intro x y hx hy
    simp [hx, hy]

/-- For fixed pairing and coefficient data, the published restricted finite-dual product
is independent of the chosen finite basis of the underlying vector space. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.restricted_product.restricted_finite_dual_product.restricted_finite_dual_product_basis_independent"]
theorem restrictedFiniteDualProduct_basis_independent
    {K : Type*} [Field K]
    {R : Type*} [CommRing R] [Algebra K R]
    {V : Type*} [AddCommGroup V] [Module K V]
    {I : Type*} [Fintype I] [DecidableEq I]
    {J : Type*} [Fintype J] [DecidableEq J]
    (e : Module.Basis I K V) (e2 : Module.Basis J K V)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (c : V →ₗ[K] V →ₗ[K] V →ₗ[K] R) :
    letI : Module R (V ⊗[K] R) :=
      (TensorProduct.comm K R V).symm.toAddEquiv.module R
    restrictedFiniteDualProduct e B hB c =
      restrictedFiniteDualProduct e2 B hB c := by
  classical
  let : Module R (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.module R
  let flip : (R ⊗[K] V) ≃ₗ[R] (V ⊗[K] R) :=
    (TensorProduct.comm K R V).symm.toAddEquiv.linearEquiv R |>.symm
  let eNative : Module.Basis I R (V ⊗[K] R) := (e.baseChange R).map flip
  have hi (i : I) : (e i) ⊗ₜ[K] (1 : R) = eNative i := by
    simp only [eNative, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change (e i) ⊗ₜ[K] (1 : R) =
      (TensorProduct.comm K V R).symm ((1 : R) ⊗ₜ[K] e i)
    exact (TensorProduct.comm_symm_tmul (R := K) (M := V) (N := R) (e i) (1 : R)).symm
  have hj (j : I) : (e j) ⊗ₜ[K] (1 : R) = eNative j := by
    simp only [eNative, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change (e j) ⊗ₜ[K] (1 : R) =
      (TensorProduct.comm K V R).symm ((1 : R) ⊗ₜ[K] e j)
    exact (TensorProduct.comm_symm_tmul (R := K) (M := V) (N := R) (e j) (1 : R)).symm
  have hpairs (i j : I) :
      (TensorProduct.comm K R V).symm
        (restrictedFiniteDualProduct e B hB c ((e i) ⊗ₜ[K] (1 : R))
          ((e j) ⊗ₜ[K] (1 : R))) =
      (TensorProduct.comm K R V).symm
        (restrictedFiniteDualProduct e2 B hB c ((e i) ⊗ₜ[K] (1 : R))
          ((e j) ⊗ₜ[K] (1 : R))) := by
    let eR : Module.Basis I R (R ⊗[K] V) := e.baseChange R
    let d := B.flip.dualBasis hB.flip e
    apply (eR.ext_elem_iff).2
    intro k
    rw [baseChange_repr_eq_pairing e B hB
      ((TensorProduct.comm K R V).symm
        (restrictedFiniteDualProduct e B hB c ((e i) ⊗ₜ[K] (1 : R))
          ((e j) ⊗ₜ[K] (1 : R)))) k]
    rw [baseChange_repr_eq_pairing e B hB
      ((TensorProduct.comm K R V).symm
        (restrictedFiniteDualProduct e2 B hB c ((e i) ⊗ₜ[K] (1 : R))
          ((e j) ⊗ₜ[K] (1 : R)))) k]
    rw [restrictedFiniteDualProduct_pairing_arbitrary e B hB c (e i) (e j) (d k)]
    rw [restrictedFiniteDualProduct_pairing_arbitrary e2 B hB c (e i) (e j) (d k)]
  apply LinearMap.ext_basis eNative eNative
  intro i j
  rw [← hi i, ← hj j]
  exact (TensorProduct.comm K R V).symm.injective (hpairs i j)

end HodgeAtoms
