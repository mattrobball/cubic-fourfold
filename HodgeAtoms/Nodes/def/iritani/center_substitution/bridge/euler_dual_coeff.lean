module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The coefficients of the product of the equivariant Euler class with a cohomology class, in either
order: the Euler class has even degree. -/
theorem laurentTensorCoeff_equivariantEulerClass_mul
    (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (x : CohomologyRing F) (c : ℤ) :
    TauCeti.laurentTensorCoeff ℂ (CohomologyRing F)
        (equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] x)) c =
      (LaurentPolynomial.C x * gradedBundleEquivariantEulerClass F W V).coeff c := by
  have hcoeff_mul_one :
      TauCeti.laurentTensorCoeff ℂ (CohomologyRing F)
        (equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] x)) c =
        TauCeti.laurentTensorCoeff ℂ (CohomologyRing F)
          (equivariantEulerClass F hW V) c * x := by
    suffices h : ∀ E : LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
        TauCeti.laurentTensorCoeff ℂ (CohomologyRing F) (E * (1 ⊗ₜ[ℂ] x)) c =
          TauCeti.laurentTensorCoeff ℂ (CohomologyRing F) E c * x from h _
    intro E
    induction E using TensorProduct.inductionOn with
    | tmul f m =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          TauCeti.laurentTensorCoeff_tmul_apply,
          TauCeti.laurentTensorCoeff_tmul_apply,
          Algebra.smul_mul_assoc]
    | add E₁ E₂ h₁ h₂ =>
        simp only [add_mul, map_add, Finsupp.add_apply, h₁, h₂]
  have hEuler :
      TauCeti.laurentTensorCoeff ℂ (CohomologyRing F)
        (equivariantEulerClass F hW V) c =
        (gradedBundleEquivariantEulerClass F W V).coeff c :=
    laurentTensorCoeff_equivariantEulerClass F hW V c
  have hcoeff_mul_C : ∀ (f : LaurentPolynomial (CohomologyRing F)) (d : ℤ),
      (f * LaurentPolynomial.C x).coeff d = f.coeff d * x := by
    intro f d
    rw [← LaurentPolynomial.single_eq_C]
    exact AddMonoidAlgebra.coeff_mul_single_zero f x d
  have hterm : ∀ (a : CohomologyRing F), Commute x a → ∀ (k : ℤ),
      Commute (LaurentPolynomial.C x)
        (LaurentPolynomial.C a * LaurentPolynomial.T k) := by
    intro a ha k
    change LaurentPolynomial.C x *
        (LaurentPolynomial.C a * LaurentPolynomial.T k) =
      (LaurentPolynomial.C a * LaurentPolynomial.T k) * LaurentPolynomial.C x
    rw [← mul_assoc, ← map_mul, mul_assoc, LaurentPolynomial.T_mul, ← mul_assoc,
      ← map_mul]
    exact congrArg (fun z => LaurentPolynomial.C z * LaurentPolynomial.T k) ha.eq
  have hgcentral :
      Commute (LaurentPolynomial.C x) (gradedBundleEquivariantEulerClass F W V) := by
    rw [gradedBundleEquivariantEulerClass_list_prod]
    apply Commute.list_prod_right
    intro factor hfactor
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hfactor
    dsimp only
    apply Commute.sum_right
    intro i hi
    apply hterm
    apply Commute.smul_right
    apply ordinaryCohomologyRing_commute_of_even (ComplexPoint F.over)
    exact even_two_mul i
  have hcentral :
      Commute x ((gradedBundleEquivariantEulerClass F W V).coeff c) := by
    have hcomm := congrArg
      (fun f : LaurentPolynomial (CohomologyRing F) => f.coeff c) hgcentral.eq
    rw [LaurentPolynomial.coeff_C_mul, hcoeff_mul_C] at hcomm
    exact hcomm
  rw [hcoeff_mul_one, hEuler]
  rw [LaurentPolynomial.coeff_C_mul]
  exact hcentral.symm

end HodgeAtoms
