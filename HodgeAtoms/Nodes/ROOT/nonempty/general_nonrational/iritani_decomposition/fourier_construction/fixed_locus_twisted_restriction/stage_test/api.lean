module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- Left cup tests detect stage tensors, including odd outputs. -/
theorem bigJFixed_stage_test {F : SmoothProjectiveComplexVariety}
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    {R : Type} [AddCommGroup R] [Module ℂ R]
    (x y : R ⊗[ℂ] CohomologyRing F) :
    let test := fun i => (TensorProduct.rid ℂ R).toLinearMap.comp
      (((cohomologyForm F).comp (LinearMap.mulLeft ℂ (φ i))).lTensor R)
    (∀ i, test i x = test i y) → x = y := by
  intro test h
  let e := complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))
  let ψ := (LinearMap.BilinForm.dualBasis (LinearMap.flip (canonicalPoincarePairing F).1)
      ((canonicalPoincarePairing F).2.flip) (φ.map e.symm)).map e
  have hc (z : CohomologyRing F) (i : I) :
      cohomologyForm F (φ i * z) = ψ.repr z i := by
    conv_lhs => rw [← ψ.sum_repr z]
    have hd (j : I) : ψ j = dualVectors F φ j := rfl
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hd, cohomologyForm_dual,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have expand (u : R ⊗[ℂ] CohomologyRing F) :
      ∑ i, test i u ⊗ₜ[ℂ] ψ i = u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ha, hb]
    | tmul r z =>
      have ht (i : I) : test i (r ⊗ₜ[ℂ] z) = ψ.repr z i • r := by
        rw [← hc]
        simp [test]
      simp only [ht, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ψ.sum_repr]
  exact (expand x).symm.trans ((Finset.sum_congr rfl fun i _ => by rw [h i]).trans (expand y))

end HodgeAtoms
