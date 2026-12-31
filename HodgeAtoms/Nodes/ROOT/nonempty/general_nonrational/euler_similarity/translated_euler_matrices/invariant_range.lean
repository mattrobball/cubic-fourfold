module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The invariant-range and restricted-matrix step: an `S`-linear operator `E` on
`S ⊗[ℂ] V` whose action on `1 ⊗ₜ i (b j)` is given by a matrix `M` over `S` preserves
the range of the scalar extension `embed = LinearMap.lTensor S i : S ⊗[ℂ] U → S ⊗[ℂ] V`,
and the matrix `M` is the matrix of a restricted operator `F` on `S ⊗[ℂ] U` in the
base-changed basis `b.baseChange S`. No injectivity of `i` is needed. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.invariant_range"]
theorem translatedEulerMatricesInvariantRange
    {S U V J : Type*} [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Fintype J]
    (b : Module.Basis J ℂ U) (i : U →ₗ[ℂ] V)
    (E : (S ⊗[ℂ] V) →ₗ[S] (S ⊗[ℂ] V)) (M : Matrix J J S)
    (hE : ∀ j, E ((1 : S) ⊗ₜ[ℂ] i (b j)) = ∑ l, M l j ⊗ₜ[ℂ] i (b l)) :
    (∀ x ∈ LinearMap.range (LinearMap.lTensor S i),
      E x ∈ LinearMap.range (LinearMap.lTensor S i)) ∧
    ∃ F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U),
      (∀ x, E ((LinearMap.lTensor S i) x) = (LinearMap.lTensor S i) (F x)) ∧
      (∀ l j, ((b.baseChange S).repr (F ((b.baseChange S) j)) l) = M l j) := by
  classical
  have hsmul : ∀ (c : S) (y : S ⊗[ℂ] U),
      (LinearMap.lTensor S i) (c • y) = c • (LinearMap.lTensor S i) y := by
    intro c y
    induction y using TensorProduct.inductionOn with
    | tmul s u =>
        simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.lTensor_tmul]
    | add a b_ ha hb =>
        simp only [smul_add, map_add, ha, hb]
  set ιL : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] V) :=
    IsLinearMap.mk' (LinearMap.lTensor S i)
      { map_add := fun x y => map_add _ _ _
        map_smul := fun c y => hsmul c y } with hιL
  set F : (S ⊗[ℂ] U) →ₗ[S] (S ⊗[ℂ] U) :=
    Matrix.toLin (b.baseChange S) (b.baseChange S) M with hF
  have h1 : ∀ j, (LinearMap.lTensor S i) ((b.baseChange S) j) =
      (1 : S) ⊗ₜ[ℂ] i (b j) := by
    intro j
    simp [Module.Basis.baseChange_apply]
  have hL : ∀ j, E ((LinearMap.lTensor S i) ((b.baseChange S) j)) =
      ∑ l, M l j ⊗ₜ[ℂ] i (b l) := by
    intro j
    rw [h1]
    exact hE j
  have hR : ∀ j, (LinearMap.lTensor S i) (F ((b.baseChange S) j)) =
      ∑ l, M l j ⊗ₜ[ℂ] i (b l) := by
    intro j
    rw [hF, Matrix.toLin_self, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hsmul, h1]
    simp [TensorProduct.smul_tmul', smul_eq_mul]
  have hcomp : ∀ x : S ⊗[ℂ] U,
      E ((LinearMap.lTensor S i) x) = (LinearMap.lTensor S i) (F x) := by
    have heq : E.comp ιL = ιL.comp F := by
      apply Module.Basis.ext (b.baseChange S)
      intro j
      simp only [LinearMap.comp_apply, hιL, IsLinearMap.mk'_apply]
      rw [hL, hR]
    intro x
    have h := LinearMap.congr_fun heq x
    simp only [LinearMap.comp_apply, hιL, IsLinearMap.mk'_apply] at h
    exact h
  refine ⟨?_, F, hcomp, ?_⟩
  · rintro t ⟨x, rfl⟩
    exact ⟨F x, (hcomp x).symm⟩
  · intro l j
    have hFj : F ((b.baseChange S) j) = ∑ k, M k j • (b.baseChange S) k := by
      rw [hF, Matrix.toLin_self]
    rw [hFj, map_sum]
    simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ]

end HodgeAtoms
