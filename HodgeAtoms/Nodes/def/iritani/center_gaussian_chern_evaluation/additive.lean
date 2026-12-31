module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.additive

public section

namespace HodgeAtoms

/-- The centre Gaussian evaluated at Chern classes is an additive map, linear over the
coefficients, that does not lower orders. -/
@[blueprint "center_gaussian_chern_evaluation_additive"]
theorem exists_centerGaussianChernEvaluation_addMonoidHom {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ)
    (ch : Fin r → R) :
    ∃ E : LaurentSeries R →+ LaurentSeries R,
      (∀ f, E f = centerGaussianChernEvaluation r hr j z ch f) ∧
      (∀ (a : R) f m, (E (HahnSeries.single 0 a * f)).coeff m = a * (E f).coeff m) ∧
      ∀ f n, (∀ k < n, f.coeff k = 0) → ∀ k < n, (E f).coeff k = 0 := by
  obtain ⟨T, hT, hTlin, hTfil⟩ := exists_ramifiedGaussian_addMonoidHom r hr j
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
  have hadd (f g : LaurentSeries R) : centerGaussianChernEvaluation r hr j z ch (f + g) =
      centerGaussianChernEvaluation r hr j z ch f +
        centerGaussianChernEvaluation r hr j z ch g := by
    refine HahnSeries.ext (funext fun m => ?_)
    have h : V (f + g) m = V f m + V g m := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, hV, hV, hV, ← HahnSeries.coeff_add, ← map_add]
      congr 2
      ext n
      rw [HahnSeries.coeff_add, HahnSeries.map_coeff, HahnSeries.map_coeff, HahnSeries.map_coeff,
        HahnSeries.coeff_add, map_add]
    rw [HahnSeries.coeff_add, hq, hq, hq, h, map_add]
  refine ⟨AddMonoidHom.mk' (centerGaussianChernEvaluation r hr j z ch) hadd, fun _ => rfl,
    fun a f m => ?_, fun f n h k hk => ?_⟩
  · change (centerGaussianChernEvaluation r hr j z ch (HahnSeries.single 0 a * f)).coeff m =
      a * (centerGaussianChernEvaluation r hr j z ch f).coeff m
    have h : V (HahnSeries.single 0 a * f) m = algebraMap R _ a * V f m := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hV, hV]
      refine Eq.trans ?_ (hTlin (MvPolynomial.C a) (f.map MvPolynomial.C) m)
      congr 2
      ext n
      rw [HahnSeries.map_coeff, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
        HahnSeries.map_coeff, map_mul]
    rw [hq, hq, h, map_mul, AlgHom.commutes]
    rfl
  · change (centerGaussianChernEvaluation r hr j z ch f).coeff k = 0
    have h0 : V f k = 0 := by
      apply Subtype.ext
      rw [hV]
      exact hTfil _ n (fun i hi => by rw [HahnSeries.map_coeff, h i hi, map_zero]) k hk
    rw [hq, h0, map_zero]

end HodgeAtoms
