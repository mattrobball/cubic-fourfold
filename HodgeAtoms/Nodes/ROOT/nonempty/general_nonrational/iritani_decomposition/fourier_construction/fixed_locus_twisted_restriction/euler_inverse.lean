module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_flow
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data

import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_laurent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms


variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme)
include hW

theorem bigJFixed_twist_cancel :
    twistCohomologyClass F hW V 1 * twistCohomologyClass F hW V (-1) = 1 := by
  let _ : Module ℚ (Polynomial (CohomologyRing F)) := Module.compHom _ (algebraMap ℚ ℂ)
  have hz := twistExponent_pow_eq_zero F V
  have hn : (-twistExponent F V) ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
    rw [← neg_one_zsmul, smul_pow, hz, smul_zero]
  rw [twistCohomologyClass_eq_sum, twistCohomologyClass_eq_sum, one_smul, neg_one_smul,
    ← exp_eq_complex_sum hz, ← exp_eq_complex_sum hn]
  exact IsNilpotent.exp_mul_exp_neg_self ⟨_,hz⟩

theorem bigJFixed_rank_cancel :
    (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) *
      (∏ α : W, equivariantEulerFactor α (bundleRank F (V α) : ℤ)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun α _ => ?_
  have ha : ((α : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (α : ℤ) ≠ 0 from fun h => hW (h ▸ α.2))
  rw [equivariantEulerFactor_def, equivariantEulerFactor_def, mul_mul_mul_comm,
    ← map_mul, ← zpow_add₀ ha, ← LaurentPolynomial.T_add, neg_add_cancel, zpow_zero,
    map_one, LaurentPolynomial.T_zero, one_mul]

theorem bigJFixed_twist_eval :
    ∃ Φ : Polynomial (CohomologyRing F) →+* LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
      (∀ q : Polynomial (CohomologyRing F), q.natDegree ≤ TopologicalSpace.dim F.over.left →
        Φ q = ∑ j ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
          LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] q.coeff j) ∧
      invTwistCohomologyClass F hW V = Φ (twistCohomologyClass F hW V (-1)) := by
  let H := CohomologyRing F
  let D := TopologicalSpace.dim F.over.left
  let A := LaurentPolynomial ℂ ⊗[ℂ] H
  let iR : H →+* A :=
    (Algebra.TensorProduct.includeRight (R := ℂ)
      (A := LaurentPolynomial ℂ) (B := H)).toRingHom
  let xLaurent : A := LaurentPolynomial.T (-1 : ℤ) ⊗ₜ[ℂ] (1 : H)
  have hiR_apply (x : H) : iR x = (1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] x := by
    change Algebra.TensorProduct.includeRight (R := ℂ)
      (A := LaurentPolynomial ℂ) (B := H) x = _
    exact Algebra.TensorProduct.includeRight_apply x
  have hiR_commute : ∀ a : H, Commute (iR a) xLaurent := by
    intro a
    dsimp only [xLaurent]
    change (iR a) * (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : H)) =
      (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : H)) * (iR a)
    rw [hiR_apply a, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    simp
  let Φ : Polynomial H →+* A :=
    Polynomial.eval₂RingHom' iR xLaurent hiR_commute
  have htwist_coeff_zero : ∀ j : ℕ, D < j →
      (twistCohomologyClass F hW V (-1)).coeff j = 0 := by
    intro j hj
    rw [twistCohomologyClass_neg_coeff (F := F) (W := W) hW V j]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [twistExponent_pow_coeff_eq_zero (F := F) (W := W) V r j hj, smul_zero]
  have hdeg_twist : (twistCohomologyClass F hW V (-1)).natDegree ≤ D :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => htwist_coeff_zero N hN
  have hΦ_eval (q : Polynomial H) (hq : q.natDegree ≤ D) :
      Φ q = ∑ j ∈ Finset.range (D + 1),
        LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] q.coeff j := by
    have hlt : q.natDegree < D + 1 := Nat.lt_succ_of_le hq
    change Polynomial.eval₂ iR xLaurent q = _
    rw [Polynomial.eval₂_eq_sum_range' (p := q) iR hlt xLaurent]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxpow : xLaurent ^ j =
        LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] (1 : H) := by
      dsimp only [xLaurent]
      rw [Algebra.TensorProduct.tmul_pow, LaurentPolynomial.T_pow]
      simp
    rw [hxpow, hiR_apply, Algebra.TensorProduct.tmul_mul_tmul]
    simp
  have hInv : invTwistCohomologyClass F hW V =
      Φ (twistCohomologyClass F hW V (-1)) := by
    rw [invTwistCohomologyClass_def (F := F) (V := V) hW, hΦ_eval _ hdeg_twist]
  exact ⟨Φ,hΦ_eval,hInv⟩

/-- In Laurent coefficients the positive normalized twist times the negative
rank monomial is inverse to the normal Euler class. -/
theorem bigJFixed_euler_inverse :
    ∃ Φ : Polynomial (CohomologyRing F) →+* LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
      (∀ q : Polynomial (CohomologyRing F), q.natDegree ≤ TopologicalSpace.dim F.over.left →
        Φ q = ∑ j ∈ Finset.range (TopologicalSpace.dim F.over.left + 1),
          LaurentPolynomial.T (-(j : ℤ)) ⊗ₜ[ℂ] q.coeff j) ∧
      ∃ inv : LaurentPolynomial (CohomologyRing F),
        inv * gradedBundleEquivariantEulerClass F W V = 1 ∧
        inv.coeff = TauCeti.laurentTensorCoeff ℂ (CohomologyRing F)
          ((∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ))) •
            Φ (twistCohomologyClass F hW V 1)) := by
  obtain ⟨Φ,hΦ,ht⟩ := bigJFixed_twist_eval F hW V
  obtain ⟨e,he,-⟩ := bigJFixed_tensor_laurent (CohomologyRing F)
  have hE : e (equivariantEulerClass F hW V) = gradedBundleEquivariantEulerClass F W V := by
    apply LaurentPolynomial.ext
    intro l
    rw [he, laurentTensorCoeff_equivariantEulerClass]
  refine ⟨Φ,hΦ,_,?_,he _⟩
  rw [← hE, ← map_mul, equivariantEulerClass_def, ht, smul_mul_assoc, mul_smul_comm,
    ← map_mul, bigJFixed_twist_cancel, map_one, smul_smul, bigJFixed_rank_cancel F hW V,
    one_smul, map_one]

end HodgeAtoms
