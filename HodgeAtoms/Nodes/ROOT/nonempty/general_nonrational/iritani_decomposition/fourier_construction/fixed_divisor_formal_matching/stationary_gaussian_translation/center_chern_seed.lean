module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.additive
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.center_root_shift
import Mathlib.RingTheory.Polynomial.Vieta

public section

namespace HodgeAtoms

/-- The product `∏ (X_i - λ)` over formal roots, expanded in elementary symmetric polynomials. -/
private theorem prod_root_sub {R : Type*} [CommRing R] (r : ℕ)
    (t : LaurentSeries (MvPolynomial (Fin r) R)) :
    ∏ i, (HahnSeries.C (MvPolynomial.X i) + t) = t ^ r + ∑ i : Fin r,
      HahnSeries.C (MvPolynomial.esymm (Fin r) R (i.val + 1)) * t ^ (r - 1 - i.val) := by
  have h := congrArg (Polynomial.eval₂ (HahnSeries.C :
    MvPolynomial (Fin r) R →+* LaurentSeries (MvPolynomial (Fin r) R)) t)
    (MvPolynomial.prod_C_add_X_eq_sum_esymm R (Fin r))
  rw [Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetSum, Fintype.card_fin,
    Finset.sum_range_succ', Finset.sum_range] at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, MvPolynomial.esymm_zero, map_one, one_mul, Nat.sub_zero] at h
  rw [Finset.prod_congr rfl fun i _ => add_comm (HahnSeries.C (MvPolynomial.X i)) t, h, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [show r - (i.val + 1) = r - 1 - i.val by omega]

/-- The centre Gaussian of `λ`, evaluated at Chern classes, is the centre Gaussian of
`(-λ) ^ r + ∑ cᵢ (-λ) ^ (r - 1 - i)`, moved by `r - 1`. -/
@[blueprint "center_gaussian_chern_seed"]
theorem centerGaussianChernEvaluation_seed {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (ch : Fin r → R)
    (m : ℤ) :
    (centerGaussianChernEvaluation r hr j z ch
        (HahnSeries.single (-1) 1)).coeff (m + ((r : ℤ) - 1)) =
      (centerGaussianChernEvaluation r hr j z ch
        ((-HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (ch i) *
          (-HahnSeries.single (-1) 1) ^ (r - 1 - i.val))).coeff m := by
  obtain ⟨E, hE, hElin, -⟩ := exists_centerGaussianChernEvaluation_addMonoidHom r hr j z ch
  obtain ⟨T, hT, hTlin, -⟩ := exists_ramifiedGaussian_addMonoidHom r hr j
    (Units.map MvPolynomial.C.toMonoidHom z) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)
  let V (f : LaurentSeries R) (m : ℤ) : MvPolynomial.symmetricSubalgebra (Fin r) R :=
    ⟨(iritaniCenterRamifiedGaussianCoefficient r hr j
      (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X
      (f.map MvPolynomial.C)).coeff m, centerGaussianSymmetricCoefficients r hr j z f m⟩
  have hV (f : LaurentSeries R) (m : ℤ) : (V f m).val = (T (f.map MvPolynomial.C)).coeff m := by
    rw [hT]
  let q := (MvPolynomial.aeval ch).comp
    (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom
  have hq (f : LaurentSeries R) (m : ℤ) :
      (centerGaussianChernEvaluation r hr j z ch f).coeff m = q (V f m) :=
    centerGaussianChernEvaluation_coeff r hr j z ch f m
  let e (i : Fin r) : MvPolynomial.symmetricSubalgebra (Fin r) R :=
    ⟨MvPolynomial.esymm (Fin r) R (i.val + 1), MvPolynomial.esymm_isSymmetric (Fin r) R _⟩
  have hqe (i : Fin r) : q (e i) = ch i := by
    change MvPolynomial.aeval ch
      ((MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm (e i)) = _
    rw [MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]
  have hmap (a : ℤ) (x : R) : (HahnSeries.single a x).map
      (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) =
        HahnSeries.single a (MvPolynomial.C x : MvPolynomial (Fin r) R) := by
    refine HahnSeries.ext (funext fun n => ?_)
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs
    · rfl
    · exact map_zero (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)
  have hlam : (HahnSeries.single (-1) (1 : R)).map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) =
      HahnSeries.single (-1) 1 :=
    (hmap (-1) 1).trans (congrArg _ (map_one (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)))
  have hpow (k : ℕ) : ((-HahnSeries.single (-1) (1 : R)) ^ k).map
      (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) = (-HahnSeries.single (-1) 1) ^ k := by
    rw [← HahnSeries.single_neg, ← HahnSeries.single_neg, HahnSeries.single_pow,
      HahnSeries.single_pow, hmap, map_pow, map_neg, map_one]
  have hsym : V (HahnSeries.single (-1) 1) (m + ((r : ℤ) - 1)) =
      V ((-HahnSeries.single (-1) 1) ^ r) m +
        ∑ i : Fin r, e i * V ((-HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) m := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, hV, hV, hlam, hpow, hT,
      ramifiedGaussian_prod_shift, ← hT]
    simp only [sub_eq_add_neg]
    rw [prod_root_sub, map_add, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Subalgebra.coe_mul, hV, hpow]
    exact hTlin _ _ m
  have h := congrArg q hsym
  rw [map_add, map_sum, ← hq, ← hq] at h
  rw [h, ← hE, ← hE, map_add, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, hqe, ← hq, ← hE]
  exact (hElin (ch i) _ m).symm

end HodgeAtoms
