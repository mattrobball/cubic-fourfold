module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_three
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_laurent
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR LaurentPolynomial

/-- The left test on an Euler-twisted dual entry is the corresponding
coordinate of the supported insertion, multiplied on the right by the stage scalar. -/
theorem bigJFixed_test_euler (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (v : CohomologyRing F) (p : Polynomial (CohomologyRing F))
    (hp : p.toLaurent = C v * gradedBundleEquivariantEulerClass F W V)
    {R : Type} [Ring R] [Algebra ℂ R] (a : LaurentPolynomial ℂ →ₐ[ℂ] R) (s : R) (r : I) :
    let Tst := (TensorProduct.rid ℂ R).toLinearMap.comp
      (((cohomologyForm F).comp (LinearMap.mulLeft ℂ v)).lTensor R)
    Tst (TensorProduct.map ((LinearMap.mulRight ℂ s).comp a.toLinearMap) LinearMap.id
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ r))) =
      a (TensorProduct.rid ℂ (LaurentPolynomial ℂ)
        ((φ.coord r).lTensor (LaurentPolynomial ℂ)
          (TauCeti.toLaurentTensor ℂ (CohomologyRing F) p))) * s := by
  intro Tst
  obtain ⟨e,he,hm⟩ := bigJFixed_tensor_laurent (CohomologyRing F)
  have hE : e (equivariantEulerClass F hw V) = gradedBundleEquivariantEulerClass F W V := by
    apply LaurentPolynomial.ext
    intro l
    rw [he, laurentTensorCoeff_equivariantEulerClass]
  have ht (q : Polynomial (CohomologyRing F)) :
      e (TauCeti.toLaurentTensor ℂ (CohomologyRing F) q) = q.toLaurent := by
    induction q using Polynomial.induction_on' with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | monomial n x => rw [TauCeti.toLaurentTensor_monomial, hm, Polynomial.toLaurent_C_mul_T]
  have hv := hm 0 v
  rw [T_zero, T_zero, mul_one] at hv
  have h : TauCeti.toLaurentTensor ℂ (CohomologyRing F) p =
      (1 ⊗ₜ[ℂ] v) * equivariantEulerClass F hw V := by
    apply e.injective
    rw [ht, hp, map_mul, hv, hE]
  have hc (z : CohomologyRing F) :
      cohomologyForm F (z * dualVectors F φ r) = φ.coord r z := by
    change _ = φ.repr z r
    conv_lhs => rw [← φ.sum_repr z]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, cohomologyForm_dual,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h]
  generalize equivariantEulerClass F hw V = E
  induction E using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [add_mul, mul_add, map_add, hx, hy]
  | tmul f z =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Tst,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, LinearMap.lTensor_tmul,
      LinearMap.mulLeft_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      ← mul_assoc, hc, map_smul, smul_mul_assoc]

end HodgeAtoms
