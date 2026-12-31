module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.CurveEnergyAndConeFiltrations
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false


/-- Graded scalar extension of an `R`-bilinear pairing `P` on an `ℕ`-graded `R`-module
`V = ⨁_k M k` to `V ⊗[R] A` using an `R`-linear involution `ι` and an `R`-linear
parity involution `σ` on an `R`-algebra `A`. On homogeneous elements `α ∈ M p`, `β ∈ V`,
and coefficients `a, b ∈ A`, it evaluates to `P α β • (ι a * (if Even p then b else σ b))`. -/
noncomputable def gradedPairingExtension
    {R : Type*} [CommRing R]
    {M : ℕ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    {A : Type*} [Ring A] [Algebra R A]
    (P : LinearMap.BilinForm R (DirectSum ℕ M))
    (ι σ : A →ₗ[R] A) :
    (DirectSum ℕ M ⊗[R] A) →ₗ[R]
      (DirectSum ℕ M ⊗[R] A) →ₗ[R] A := by
  classical
  let V := DirectSum ℕ M
  let step : ∀ p : ℕ, M p →ₗ[R] A →ₗ[R] (V ⊗[R] A) →ₗ[R] A := fun p =>
    { toFun := fun α =>
        { toFun := fun a =>
            TensorProduct.lift
              { toFun := fun β =>
                  { toFun := fun b =>
                      P (DirectSum.of M p α) β •
                        (ι a * (if Even p then b else σ b))
                    map_add' := fun b₁ b₂ => by
                      split_ifs <;> simp [map_add, mul_add, smul_add]
                    map_smul' := fun c b => by
                      simp only [RingHom.id_apply]
                      split_ifs
                      · rw [Algebra.mul_smul_comm, smul_comm]
                      · rw [map_smul, Algebra.mul_smul_comm, smul_comm] }
                map_add' := fun β₁ β₂ => by
                  apply LinearMap.ext; intro b
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                    LinearMap.map_add, add_smul]
                map_smul' := fun c β => by
                  apply LinearMap.ext; intro b
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                    RingHom.id_apply, LinearMap.map_smul, smul_eq_mul, mul_smul] }
          map_add' := fun a₁ a₂ => by
            apply TensorProduct.ext'; intro β b
            simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk, map_add, add_mul, smul_add]
          map_smul' := fun c a => by
            apply TensorProduct.ext'; intro β b
            simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk, map_smul, Algebra.smul_mul_assoc, RingHom.id_apply]
            exact smul_comm _ _ _ }
      map_add' := fun α₁ α₂ => by
        apply LinearMap.ext; intro a
        apply TensorProduct.ext'; intro β b
        change P (DirectSum.of M p (α₁ + α₂)) β •
            (ι a * (if Even p then b else σ b)) =
          P (DirectSum.of M p α₁) β •
            (ι a * (if Even p then b else σ b)) +
          P (DirectSum.of M p α₂) β •
            (ι a * (if Even p then b else σ b))
        rw [map_add, map_add, LinearMap.add_apply, add_smul]
      map_smul' := fun c α => by
        apply LinearMap.ext; intro a
        apply TensorProduct.ext'; intro β b
        change P (DirectSum.of M p (c • α)) β •
            (ι a * (if Even p then b else σ b)) =
          c • (P (DirectSum.of M p α) β •
            (ι a * (if Even p then b else σ b)))
        rw [← DirectSum.lof_eq_of R, map_smul, map_smul, LinearMap.smul_apply,
          smul_eq_mul, mul_smul, DirectSum.lof_eq_of R] }
  exact TensorProduct.lift (DirectSum.toModule R ℕ _ step)




end HodgeAtoms
