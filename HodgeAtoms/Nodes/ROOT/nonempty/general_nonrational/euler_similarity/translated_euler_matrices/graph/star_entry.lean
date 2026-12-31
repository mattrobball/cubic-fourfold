module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.initial_base_operator.algebra
import Mathlib.RingTheory.TensorProduct.Free

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- Coordinates of left multiplication by the pulled back Euler field, with the
coefficient of the Euler field on the left of each structure constant. -/
theorem translatedEulerStarEntry {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype I] [DecidableEq I] (A : AlgCat ℂ) (b : Module.Basis I ℂ V)
    (c₁ : V) (deg : I → ℕ) (u : I → A) (dual : I → V) (c : I → I → I → A)
    (star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V))
    (hlin : ∀ (a : A) (x y : A ⊗[ℂ] V), star (a • x) y = a • star x y)
    (hprod : ∀ i j, star ((1 : A) ⊗ₜ[ℂ] b i) ((1 : A) ⊗ₜ[ℂ] b j) =
      ∑ k, c i j k • ((1 : A) ⊗ₜ[ℂ] dual k)) (l j : I) :
    (b.baseChange A).repr
      (star (TensorProduct.comm ℂ V A (pullbackEulerField A c₁ b deg u))
        ((1 : A) ⊗ₜ[ℂ] b j)) l =
      ∑ i, ∑ k, (algebraMap ℂ A (b.repr c₁ i) + (1 - (deg i : ℂ) / 2) • u i) *
        c i j k * algebraMap ℂ A (b.repr (dual k) l) := by
  let E := TensorProduct.comm ℂ V A (pullbackEulerField A c₁ b deg u)
  let T := Algebra.TensorProduct.basis (R := ℂ) A b
  have hE : E = ∑ i, (algebraMap ℂ A (b.repr c₁ i) + (1 - (deg i : ℂ) / 2) • u i) •
      ((1 : A) ⊗ₜ[ℂ] b i) := by
    refine (T.sum_repr E).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T i = (1 : A) ⊗ₜ[ℂ] b i from Algebra.TensorProduct.basis_apply b i,
        tensorBasis_repr_comm_pullbackEulerField_basis A b c₁ deg u i]
  dsimp only [E] at hE
  rw [← AddMonoidHom.flip_apply, hE, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidHom.flip_apply, hlin, hprod, Finset.smul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, map_smul, Finsupp.smul_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def (b.repr (dual k) l) (1 : A), mul_one, smul_eq_mul]

end HodgeAtoms
