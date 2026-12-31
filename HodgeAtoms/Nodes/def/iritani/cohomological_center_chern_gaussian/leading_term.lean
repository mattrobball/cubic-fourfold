module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.inverse_lambda_mul
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.additive
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.constant_term

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- Order and constant term of the center Gaussian on the module part of a square-zero
extension. -/
private theorem centerGaussianModule_constant {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℂ R]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (u : Rˣ) (ch : Fin r → R)
    (f : LaurentSeries M) (hf : ∀ k < 0, f.coeff k = 0) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    let T (n : ℤ) : M := TrivSqZeroExt.sndHom R M
      ((centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom u) (incl ∘ ch)
        (f.map (TrivSqZeroExt.inrHom R M))).coeff n)
    (∀ k < 0, T k = 0) ∧ T 0 = f.coeff 0 := by
  let E := TrivSqZeroExt R M
  let incl : R →+* E := TrivSqZeroExt.inlHom R M
  letI : Algebra ℂ E := (incl.comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
  letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
  dsimp only
  have h0 : ∀ k < 0, (f.map (TrivSqZeroExt.inrHom R M)).coeff k = (0 : E) := fun k hk => by
    rw [HahnSeries.map_coeff, hf k hk, map_zero]
  obtain ⟨G, hG, -, hfil⟩ := exists_centerGaussianChernEvaluation_addMonoidHom r hr j
    (Units.map incl.toMonoidHom u) (incl ∘ ch)
  refine ⟨fun k hk => ?_, ?_⟩
  · have h1 := hfil _ 0 h0 k hk
    rw [hG] at h1
    exact (congrArg (TrivSqZeroExt.sndHom R M) h1).trans (map_zero _)
  · have h1 := centerGaussianChernEvaluation_coeff_zero r hr j
      (Units.map incl.toMonoidHom u) (incl ∘ ch) _ h0
    refine (congrArg (TrivSqZeroExt.sndHom R M) h1).trans ?_
    rw [HahnSeries.map_coeff]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cohomologicalCenterChernGaussian_constant (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (hf : ∀ k < 0, f.coeff k = 0) :
    (∀ k < 0, (cohomologicalCenterChernGaussian F r hr j ch f).coeff k = 0) ∧
      (cohomologicalCenterChernGaussian F r hr j ch f).coeff 0 = f.coeff 0 := by
  let B := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R := ↥(Subalgebra.center ℂ B)
  let scalar : R →+* B := (Subalgebra.center ℂ B).val.toRingHom
  letI left : Module R B := Module.compHom B scalar
  letI right : Module Rᵐᵒᵖ B :=
    Module.compHom B (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R B left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let u : Bˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : B), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : B), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  have h := @centerGaussianModule_constant R B _ _ left right symmetric _ r hr j z ch f hf
  simp only [cohomologicalCenterChernGaussian_def, HahnSeries.map_coeff]
  exact h

/-- The leading term of the center Gaussian. If the input has no powers of `λ` above `λ ^ p`, the
transform has no powers of `q ^ (-1 / (r - 1))` below `-p`, and its coefficient there is
`lambdaPhase r j ^ p` times the coefficient of `λ ^ p`. -/
@[blueprint "cohomological_center_chern_gaussian.leading_term"]
theorem cohomologicalCenterChernGaussian_leading_term (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (p : ℕ) (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (hf : ∀ k < -(p : ℤ), f.coeff k = 0) :
    (∀ k < -(p : ℤ), (cohomologicalCenterChernGaussian F r hr j ch f).coeff k = 0) ∧
      (cohomologicalCenterChernGaussian F r hr j ch f).coeff (-(p : ℤ)) =
        lambdaPhase r j ^ p • f.coeff (-(p : ℤ)) := by
  induction p generalizing f with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, pow_zero, one_smul] at hf ⊢
    exact cohomologicalCenterChernGaussian_constant F r hr j ch f hf
  | succ p ih =>
    let f' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
      HahnSeries.single 1 1 * f
    have hf' (n : ℤ) : f'.coeff n = f.coeff (n - 1) := by
      change (HahnSeries.single 1 1 * f).coeff n = _
      rw [HahnSeries.coeff_single_mul, one_mul]
    have hrec := cohomologicalCenterChernGaussian_inverseLambdaMul F r hr j ch f' f
      (fun n => by rw [hf', add_sub_cancel_right])
    obtain ⟨hlow, hlead⟩ := ih f' fun k hk => by
      rw [hf']
      exact hf _ (by push_cast; omega)
    push_cast at hf ⊢
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hrec k, hlow k (by omega), hlow (k + 1) (by omega)]
      simp only [mul_zero, smul_zero, add_zero]
    · rw [hrec, hlow (-((p : ℤ) + 1)) (by omega), show -((p : ℤ) + 1) + 1 = -(p : ℤ) by ring,
        hlead, hf', show -(p : ℤ) - 1 = -((p : ℤ) + 1) by ring]
      simp only [mul_zero, smul_zero, add_zero]
      rw [smul_smul, pow_succ']

end HodgeAtoms
