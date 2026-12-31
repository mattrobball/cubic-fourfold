module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- In the basis one tensor b of a tensor product, the coordinates of the commuted
Euler field are the coefficient of c1 plus the scaled parameters. -/
theorem tensorBasis_repr_comm_pullbackEulerField
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : AlgCat ℂ) (b : Module.Basis I ℂ V) (v : J → V)
    (c₁ : V) (deg : J → ℕ) (u : J → A) (i : I) :
    (Algebra.TensorProduct.basis (R := ℂ) A b).repr
        (TensorProduct.comm ℂ V A (pullbackEulerField A c₁ v deg u)) i =
      algebraMap ℂ A (b.repr c₁ i) +
        ∑ l, ((1 - (deg l : ℂ) / 2) • u l) * algebraMap ℂ A (b.repr (v l) i) := by
  classical
  rw [pullbackEulerField_def]
  have h1 : (Algebra.TensorProduct.basis (R := ℂ) A b).repr
      (TensorProduct.comm ℂ V A (c₁ ⊗ₜ[ℂ] (1 : A))) i =
      algebraMap ℂ A (b.repr c₁ i) := by
    rw [TensorProduct.comm_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp
  have hterm : ∀ l : J,
      (Algebra.TensorProduct.basis (R := ℂ) A b).repr
        (TensorProduct.comm ℂ V A
          (v l ⊗ₜ[ℂ] ((1 - (deg l : ℂ) / 2) • u l))) i =
        ((1 - (deg l : ℂ) / 2) • u l) * algebraMap ℂ A (b.repr (v l) i) := by
    intro l
    rw [TensorProduct.comm_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp [Finsupp.smul_apply, smul_eq_mul]
  have hsplit : (Algebra.TensorProduct.basis (R := ℂ) A b).repr
      (TensorProduct.comm ℂ V A
        (c₁ ⊗ₜ[ℂ] (1 : A) +
          ∑ l, v l ⊗ₜ[ℂ] ((1 - (deg l : ℂ) / 2) • u l))) =
      (Algebra.TensorProduct.basis (R := ℂ) A b).repr
        (TensorProduct.comm ℂ V A (c₁ ⊗ₜ[ℂ] (1 : A))) +
      ∑ l, (Algebra.TensorProduct.basis (R := ℂ) A b).repr
        (TensorProduct.comm ℂ V A
          (v l ⊗ₜ[ℂ] ((1 - (deg l : ℂ) / 2) • u l))) := by
    simp only [map_add, map_sum]
  rw [hsplit, Finsupp.add_apply, Finsupp.finsetSum_apply, h1]
  simp only [hterm]

/-- The coordinate of the commuted Euler field when the family is a basis itself. -/
theorem tensorBasis_repr_comm_pullbackEulerField_basis
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : AlgCat ℂ) (b : Module.Basis I ℂ V)
    (c₁ : V) (deg : I → ℕ) (u : I → A) (i : I) :
    (Algebra.TensorProduct.basis (R := ℂ) A b).repr
        (TensorProduct.comm ℂ V A (pullbackEulerField A c₁ b deg u)) i =
      algebraMap ℂ A (b.repr c₁ i) + (1 - (deg i : ℂ) / 2) • u i := by
  rw [tensorBasis_repr_comm_pullbackEulerField A b b c₁ deg u i]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [Module.Basis.repr_self, Finsupp.single_apply, hli]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The coordinate of the commuted Euler field when the vector family is indexed
through an arbitrary map into a basis. -/
theorem tensorBasis_repr_comm_pullbackEulerField_family_basis
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : AlgCat ℂ) (b : Module.Basis I ℂ V) (f : J → I)
    (c₁ : V) (deg : J → ℕ) (u : J → A) (i : I) :
    (Algebra.TensorProduct.basis (R := ℂ) A b).repr
        (TensorProduct.comm ℂ V A
          (pullbackEulerField A c₁ (fun j => b (f j)) deg u)) i =
      algebraMap ℂ A (b.repr c₁ i) +
        ∑ j : J, if f j = i then ((1 - (deg j : ℂ) / 2) • u j) else 0 := by
  rw [tensorBasis_repr_comm_pullbackEulerField A b (fun j => b (f j)) c₁ deg u i]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hval : b.repr (b (f j)) i = if f j = i then (1 : ℂ) else 0 := by
    simp [Finsupp.single_apply]
  rw [hval]
  by_cases h : f j = i <;> simp [h]

/-- The coordinates of a mapped basis vector in the mapped basis. -/
theorem basis_map_repr_apply
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {I : Type*} [Fintype I]
    (b : Module.Basis I ℂ V) (e : V ≃ₗ[ℂ] W) (x : V) (i : I) :
    (b.map e).repr (e x) i = b.repr x i := by
  rw [Module.Basis.map_repr]
  simp

/-- The coordinates of the image of a basis vector in a mapped basis. -/
theorem basis_map_repr_self
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ V) (e : V ≃ₗ[ℂ] W) (i j : I) :
    (b.map e).repr (e (b i)) j = if i = j then (1 : ℂ) else 0 := by
  rw [Module.Basis.map_repr]
  simp [Finsupp.single_apply]

/-- The matrix of a map into a base-changed tensor product in the tensor-product basis
is obtained by applying the linear map on coefficients to the basis coordinates. -/
theorem basis_toMatrix_tensorProduct_map
    {A L V : Type*} [Ring A] [Algebra ℂ A] [CommRing L] [Algebra ℂ L]
    [AddCommGroup V] [Module ℂ V]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (ρ : A →ₗ[ℂ] L) (b : Module.Basis I ℂ V) (f : J → A ⊗[ℂ] V)
    (i : I) (j : J) :
    (Algebra.TensorProduct.basis (R := ℂ) L b).toMatrix
        (fun k => TensorProduct.map ρ LinearMap.id (f k)) i j =
      ρ ((Algebra.TensorProduct.basis (R := ℂ) A b).repr (f j) i) := by
  classical
  let c := (Algebra.TensorProduct.basis (R := ℂ) A b).repr (f j)
  have hsum : f j = ∑ k, c k ⊗ₜ[ℂ] b k := by
    conv_lhs => rw [← (Algebra.TensorProduct.basis (R := ℂ) A b).sum_repr (f j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply]
    exact (TensorProduct.tmul_eq_smul_one_tmul (R := ℂ) (c k) (b k)).symm
  rw [Module.Basis.toMatrix_apply]
  conv_lhs => rw [hsum]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, Finsupp.finsetSum_apply]
  have hterm : ∀ k : I,
      (Algebra.TensorProduct.basis (R := ℂ) L b).repr (ρ (c k) ⊗ₜ[ℂ] b k) i =
        if k = i then ρ (c k) else 0 := by
    intro k
    rw [Algebra.TensorProduct.basis_repr_tmul, Module.Basis.repr_self]
    simp [Finsupp.mapRange_single, Finsupp.smul_single, Finsupp.single_apply]
  simp only [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos rfl]
    rfl
  · intro k _ hki
    exact ite_eq_right_iff.mpr (fun h => absurd h hki)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end HodgeAtoms
