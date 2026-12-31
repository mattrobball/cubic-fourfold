module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- An element of `V ⊗[R] T` has support in `S` for the basis `c` of `V`: its `c`-coordinates
outside `S` vanish. -/
def IsBasisSupported {R T V J : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]
    [AddCommMonoid V] [Module R V]
    (c : Module.Basis J R V) (S : Finset J) (y : V ⊗[R] T) : Prop :=
  ∀ i ∉ S, LinearMap.rTensor T (c.coord i) y = 0

/-- The coordinate characterization of basis support. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.is_basis_supported_iff"]
theorem isBasisSupported_iff
    {R T V J : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]
    [AddCommMonoid V] [Module R V]
    (c : Module.Basis J R V) (S : Finset J) (y : V ⊗[R] T) :
    IsBasisSupported c S y ↔
      ∀ i ∉ S, LinearMap.rTensor T (c.coord i) y = 0 :=
  Iff.rfl

/-- Right tensoring by a matrix fixes every tensor supported on columns that are unit vectors. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.supported_matrix_action"]
theorem isBasisSupported_rTensor_matrixToLin
    {T V : Type} [Ring T] [Algebra ℂ T] [AddCommGroup V] [Module ℂ V]
    {J : Type} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ V)
    (S : Finset J) (M : Matrix J J ℂ)
    (hcol : ∀ α ∈ S, ∀ β, M β α = if β = α then 1 else 0)
    (y : V ⊗[ℂ] T) (hy : IsBasisSupported c S y) :
    LinearMap.rTensor T (Matrix.toLin c c M) y = y := by
  have hrepr :
      ∀ z : V ⊗[ℂ] T, z = ∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
        (LinearMap.rTensor T (c.coord i) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v t =>
        conv_lhs => rw [← Module.Basis.sum_repr c v]
        rw [TensorProduct.sum_tmul]
        apply Finset.sum_congr rfl
        intro i _
        simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply,
          TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
    | add x y hx hy =>
        calc
          x + y =
              (∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                (LinearMap.rTensor T (c.coord i) x))) +
                ∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                  (LinearMap.rTensor T (c.coord i) y)) := by
                exact congrArg₂ (· + ·) hx hy
          _ = ∑ i, (c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                (LinearMap.rTensor T (c.coord i) x)) +
              c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                (LinearMap.rTensor T (c.coord i) y))) := by
                rw [Finset.sum_add_distrib]
          _ = ∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                (LinearMap.rTensor T (c.coord i) (x + y))) := by
                apply Finset.sum_congr rfl
                intro i _
                simp only [map_add, TensorProduct.tmul_add]
  rw [hrepr y, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [LinearMap.rTensor_tmul]
  by_cases hα : α ∈ S
  · have hMα : Matrix.toLin c c M (c α) = c α := by
      rw [Matrix.toLin_self]
      simp [hcol α hα]
    rw [hMα]
  · have hc0 : TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord α) y) = 0 := by
      rw [hy α hα, map_zero]
    rw [hc0, TensorProduct.tmul_zero, TensorProduct.tmul_zero]

end HodgeAtoms
