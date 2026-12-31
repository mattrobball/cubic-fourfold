module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.formula_linear

public noncomputable section
namespace HodgeAtoms
/-- Square-zero evaluation of the center Gaussian is linear in its Laurent input. -/
theorem centerGaussianModule_linear {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (u : Eˣ) (ch : Fin r → E),
    (∀ (f g : LaurentSeries E) (m : ℤ),
      TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j u ch (f + g)).coeff m) =
        TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j u ch f).coeff m) +
        TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j u ch g).coeff m)) ∧
    (∀ (b : R) (f : LaurentSeries E) (m : ℤ),
      TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j u ch (b • f)).coeff m) =
        b • TrivSqZeroExt.sndHom R M ((centerGaussianChernEvaluation r hr j u ch f).coeff m)) := by
  have weighted_add {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
      (weights : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (weights i : ℚ)) ≠ 0)
      (u : Rˣ) (f g : LaurentSeries R) :
      weightedStationaryGaussianSeries weights roots hc u (f + g) =
        weightedStationaryGaussianSeries weights roots hc u f +
        weightedStationaryGaussianSeries weights roots hc u g := by
    have hrep : ∀ (h : LaurentSeries R) (N : ℤ), N ≤ h.order →
        h = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R
          (PowerSeries.X ^ (h.order - N).toNat * h.powerSeriesPart) := by
      intro h N hN
      rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
        one_mul, Int.toNat_of_nonneg (sub_nonneg.2 hN), add_sub_cancel,
        LaurentSeries.single_order_mul_powerSeriesPart]
    obtain ⟨Pf, hf⟩ : ∃ P : PowerSeries R,
        f = HahnSeries.single (min f.order g.order) 1 * HahnSeries.ofPowerSeries ℤ R P :=
      ⟨_, hrep f _ (min_le_left _ _)⟩
    obtain ⟨Pg, hg⟩ : ∃ P : PowerSeries R,
        g = HahnSeries.single (min f.order g.order) 1 * HahnSeries.ofPowerSeries ℤ R P :=
      ⟨_, hrep g _ (min_le_right _ _)⟩
    have hfg : f + g = HahnSeries.single (min f.order g.order) 1 *
        HahnSeries.ofPowerSeries ℤ R (Pf + Pg) := by
      rw [map_add, mul_add, ← hf, ← hg]
    rw [weightedStationaryGaussianSeries_normalizationIndependence _ _ hc u (f + g) _ _ hfg,
      weightedStationaryGaussianSeries_normalizationIndependence _ _ hc u f _ _ hf,
      weightedStationaryGaussianSeries_normalizationIndependence _ _ hc u g _ _ hg,
      (weightedStationaryGaussianSeries_formulaLinear _ _ hc u _ 0 Pf Pg).1]
  have weighted_smul {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
      (weights : ι → ℚˣ) (roots : ι → R) (hc : (∑ i, (weights i : ℚ)) ≠ 0)
      (u : Rˣ) (b : R) (f : LaurentSeries R) :
      weightedStationaryGaussianSeries weights roots hc u (HahnSeries.C b * f) =
        HahnSeries.C b * weightedStationaryGaussianSeries weights roots hc u f := by
    have hf : f = HahnSeries.single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart :=
      (LaurentSeries.single_order_mul_powerSeriesPart f).symm
    have hbf : HahnSeries.C b * f = HahnSeries.single f.order 1 *
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.C b * f.powerSeriesPart) := by
      rw [map_mul, HahnSeries.ofPowerSeries_C, mul_left_comm, ← hf]
    rw [weightedStationaryGaussianSeries_normalizationIndependence _ _ hc u _ _ _ hbf,
      weightedStationaryGaussianSeries_normalizationIndependence _ _ hc u f _ _ hf,
      (weightedStationaryGaussianSeries_formulaLinear _ _ hc u _ b f.powerSeriesPart 0).2]
  have ramified_add {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
      [IsScalarTower ℚ ℂ R] (u : Rˣ) (roots : Fin r → R)
      (f g : LaurentSeries R) (m : ℤ) :
      (iritaniCenterRamifiedGaussianCoefficient r hr j u roots (f + g)).coeff m =
        (iritaniCenterRamifiedGaussianCoefficient r hr j u roots f).coeff m +
        (iritaniCenterRamifiedGaussianCoefficient r hr j u roots g).coeff m := by
    have hc : (∑ i : Option (Fin r),
        (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
      have hr1 : (r : ℚ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
      simp [Fintype.sum_option]
      exact fun h => hr1 (by linarith)
    simp only [iritaniCenterRamifiedGaussianCoefficient_coeff,
      iritaniCenterFormalGaussianPrescription_eq r hr u roots 1 _ hc, one_mul,
      weighted_add, HahnSeries.coeff_add, mul_add]
  have ramified_smul {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
      [IsScalarTower ℚ ℂ R] (u : Rˣ) (roots : Fin r → R)
      (b : R) (f : LaurentSeries R) (m : ℤ) :
      (iritaniCenterRamifiedGaussianCoefficient r hr j u roots (HahnSeries.C b * f)).coeff m =
        b * (iritaniCenterRamifiedGaussianCoefficient r hr j u roots f).coeff m := by
    have hc : (∑ i : Option (Fin r),
        (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
      have hr1 : (r : ℚ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
      simp [Fintype.sum_option]
      exact fun h => hr1 (by linarith)
    simp only [iritaniCenterRamifiedGaussianCoefficient_coeff,
      iritaniCenterFormalGaussianPrescription_eq r hr u roots 1 _ hc, one_mul]
    rw [weighted_smul]
    simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    ring
  have evaluation_add {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
      [IsScalarTower ℚ ℂ R] (u : Rˣ) (ch : Fin r → R)
      (f g : LaurentSeries R) (m : ℤ) :
      (centerGaussianChernEvaluation r hr j u ch (f + g)).coeff m =
        (centerGaussianChernEvaluation r hr j u ch f).coeff m +
        (centerGaussianChernEvaluation r hr j u ch g).coeff m := by
    let P (t : LaurentSeries R) : MvPolynomial.symmetricSubalgebra (Fin r) R :=
      ⟨(iritaniCenterRamifiedGaussianCoefficient r hr j
        (Units.map MvPolynomial.C.toMonoidHom u) MvPolynomial.X
        (t.map MvPolynomial.C)).coeff m, centerGaussianSymmetricCoefficients r hr j u t m⟩
    let Q := (MvPolynomial.aeval ch).comp
      (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom
    have hp : P (f + g) = P f + P g := by
      apply Subtype.ext
      change (iritaniCenterRamifiedGaussianCoefficient r hr j
        (Units.map MvPolynomial.C.toMonoidHom u) MvPolynomial.X
        ((f + g).map MvPolynomial.C)).coeff m = _
      have hm : (f + g).map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) =
          f.map MvPolynomial.C + g.map MvPolynomial.C := by
        ext n
        simp only [HahnSeries.map_coeff, HahnSeries.coeff_add, map_add]
      rw [hm, ramified_add]
      rfl
    simp only [centerGaussianChernEvaluation_coeff]
    change Q (P (f + g)) = Q (P f) + Q (P g)
    rw [hp, map_add]
  have evaluation_smul {R : Type} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
      [IsScalarTower ℚ ℂ R] (u : Rˣ) (ch : Fin r → R)
      (b : R) (f : LaurentSeries R) (m : ℤ) :
      (centerGaussianChernEvaluation r hr j u ch (HahnSeries.C b * f)).coeff m =
        b * (centerGaussianChernEvaluation r hr j u ch f).coeff m := by
    let P (t : LaurentSeries R) : MvPolynomial.symmetricSubalgebra (Fin r) R :=
      ⟨(iritaniCenterRamifiedGaussianCoefficient r hr j
        (Units.map MvPolynomial.C.toMonoidHom u) MvPolynomial.X
        (t.map MvPolynomial.C)).coeff m, centerGaussianSymmetricCoefficients r hr j u t m⟩
    let Q := (MvPolynomial.aeval ch).comp
      (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom
    have hp : P (HahnSeries.C b * f) = b • P f := by
      apply Subtype.ext
      rw [Subalgebra.coe_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      change (iritaniCenterRamifiedGaussianCoefficient r hr j
        (Units.map MvPolynomial.C.toMonoidHom u) MvPolynomial.X
        ((HahnSeries.C b * f).map MvPolynomial.C)).coeff m =
        MvPolynomial.C b * (P f).val
      have hm : (HahnSeries.C b * f).map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) =
          HahnSeries.C (MvPolynomial.C b) * f.map MvPolynomial.C := by
        ext n
        simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
          HahnSeries.map_coeff, smul_eq_mul, map_mul]
      rw [hm, ramified_smul]
    simp only [centerGaussianChernEvaluation_coeff]
    change Q (P (HahnSeries.C b * f)) = b * Q (P f)
    rw [hp, map_smul, smul_eq_mul]
  dsimp only
  let E := TrivSqZeroExt R M
  let incl : R →+* E := TrivSqZeroExt.inlHom R M
  letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
  letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
  intro u ch
  refine ⟨?_, ?_⟩
  · intro f g m
    rw [evaluation_add, map_add]
  · intro b f m
    have hm : (b • f : LaurentSeries E) = HahnSeries.C (incl b) * f := by
      apply HahnSeries.ext
      funext n
      simp only [HahnSeries.coeff_smul, HahnSeries.C_mul_eq_smul, smul_eq_mul]
      exact (TrivSqZeroExt.inl_mul_eq_smul b (f.coeff n)).symm
    rw [hm, evaluation_smul]
    have hb (x : E) : (incl b * x).snd = b • x.snd := by
      change (TrivSqZeroExt.inl b * x : TrivSqZeroExt R M).snd = b • x.snd
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        smul_zero, add_zero]
    change (incl b * _ : E).snd = b • (show E from _).snd
    exact hb _
end HodgeAtoms
